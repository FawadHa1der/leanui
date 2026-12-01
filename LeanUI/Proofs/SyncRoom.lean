module
public import LeanUI.Sync.Room
public import LeanUI.Proofs.SyncSequencer
/-!
# The room, machine-checked

Theorems about `LeanUI.Sync.Room`, the pure functions a server applies to its state. They are
about those functions, for every state, every body and every limit: what a function answers and
what state it leaves. They are not about the HTTP route (`LeanUI.Server.Sync`), which applies
`Room.step` and is tested; the status codes are the route's, and what a tab does with an answer
is the wrapper's.

**A request that is not admitted changes nothing.**

* `Room.admit_ok_iff`, `Room.sync_error`: the gate admits a body exactly when it is within
  `maxBytes`, decodes to a request with at most `maxMsgs` messages and at most `maxMsgBytes`
  bytes of them, for the room's epoch, with the secret of its id; and for every other body the
  state after `Room.sync` is the state before.
* `Room.sync_refuses`: in particular, if the body is not a request, or is one for another epoch,
  or one whose id and secret this epoch did not give out, the state after `Room.sync` is the
  state before, and the answer is one of the four refusals.

**An admitted request does what the model sequencer does.** `Room.model` is the model sequencer
(`LeanUI.Sync.Server`) that holds the room's log, and `Room.Inv` is the room's invariant (its
table of sequence numbers is right for its log, it is within its limits, and its log holds only
what the gate lets in).

* `Room.accept_eq_model`: for a room with the invariant and a request whose ops leave the log
  within `maxLog`, the log afterwards is the model's log after `Server.submit` of the request's
  ops in order; the answer is the model's slice from the request's `start`, of at most
  `maxReply` entries; or, only if the request may wait, that slice is empty and fewer than
  `maxWaiting` requests are held, the request is held. Epoch and ids are unchanged.
* `Room.resume_eq_model`: a held request is answered with the model's slice.

So for as long as an epoch lasts, a room's log grows only by `Server.submit` and its answers are
slices of that log, which is what the model of `LeanUI.Proofs.Sync` assumes of its sequencer.
That is as far as these theorems go: no theorem says that the tabs, the route and the network
between them behave like the events of that model.

**The secret.**

* `Room.join_fresh`: within the limit, `join` gives the next id of the epoch (one more than the
  number of ids given out), with the given secret, and changes nothing else. By `Room.inv_run`
  the log holds nothing under that id.
* `Room.step_spares`, `Room.run_spares`: a request that does not carry the secret of id `j`
  either starts the room over, which drops every entry, or leaves the entries under id `j` as
  they are and leaves `j` its secret; so every list of such requests leaves them as they are for
  as long as the epoch lasts. With the line above, this is what the model's hypothesis `OwnId`
  comes to on a server: under id `j`, only requests that carry `j`'s secret write. That only tab
  `j` has that secret is outside these proofs (a random number that is not guessed, a transport
  that does not leak it).

**At the limits.**

* `Room.admit_tooLarge`: a body over `maxBytes`, or with more than `maxMsgs` messages, or with
  more than `maxMsgBytes` bytes of messages, is refused, so by `Room.sync_error` it changes
  nothing.
* `Room.entries_le`: no answer carries more than `maxReply` entries.
* `Room.sync_not_hold`: with `maxWaiting` requests held, no further request is held: it is
  answered at once.
* `Room.join_full`: with `maxIds` ids given out, `join` starts the room over: the next epoch, an
  empty log, and the joining tab as its first id.
* `Room.accept_log_full`: a request whose ops would make the log longer than `maxLog` starts the
  room over instead, and is answered `gone`.
* `Room.inv_run`: from a new room with `maxIds` at least 1, after every list of requests
  (`Room.Req`: joins, sync bodies of any content, resumes), the invariant holds: the log is
  within `maxLog`, the ids within `maxIds`, the held requests within `maxWaiting`, the table is
  right, no entry is under an id that has not been given out, and no entry is longer than
  `maxMsgBytes`.
* `Room.epoch_le_run`: the epoch never goes down. With `Room.sync_refuses`: once a room has
  started over, a request made for an earlier epoch never changes it again.

No `sorry`, standard axioms only: the `#guard_msgs` blocks at the end check that on every
`lake build` for each theorem named above.
-/
@[expose] public section
namespace LeanUI.Sync
namespace Room

/-! ## The gate -/

theorem knows_iff (st : Room) (id secret : Nat) :
    st.knows id secret = true ↔ id ≠ 0 ∧ st.secrets[id - 1]? = some secret := by
  simp [knows]

/-- What it takes to be admitted. -/
theorem admit_ok_iff (lim : Limits) (st : Room) (body : String) (q : Proto.Request) :
    st.admit lim body = .ok q ↔
      body.utf8ByteSize ≤ lim.maxBytes ∧ Proto.decodeRequest body = some q ∧ q.msgs.length ≤ lim.maxMsgs ∧
      Proto.bytes q.msgs ≤ lim.maxMsgBytes ∧ q.epoch = st.epoch ∧ st.knows q.id q.secret = true := by
  unfold admit
  by_cases h1 : lim.maxBytes < body.utf8ByteSize
  · simp only [h1, ↓reduceIte]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h
    · omega
  · simp only [h1, ↓reduceIte]
    cases hd : Proto.decodeRequest body with
    | none =>
      refine ⟨fun h => ?_, fun h => ?_⟩
      · cases h
      · cases h.2.1
    | some q' =>
      simp only
      by_cases h2 : lim.maxMsgs < q'.msgs.length
      · simp only [h2, ↓reduceIte]
        refine ⟨fun h => ?_, fun h => ?_⟩
        · cases h
        · obtain ⟨_, e, h, _⟩ := h
          cases e; omega
      · simp only [h2, ↓reduceIte]
        by_cases h2' : lim.maxMsgBytes < Proto.bytes q'.msgs
        · simp only [h2', ↓reduceIte]
          refine ⟨fun h => ?_, fun h => ?_⟩
          · cases h
          · obtain ⟨_, e, _, h, _⟩ := h
            cases e; omega
        · simp only [h2', ↓reduceIte]
          by_cases h3 : q'.epoch = st.epoch
          · simp only [h3, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
            cases h4 : st.knows q'.id q'.secret with
            | false =>
              simp only [Bool.not_false, ↓reduceIte]
              refine ⟨fun h => ?_, fun h => ?_⟩
              · cases h
              · obtain ⟨_, e, _, _, _, h⟩ := h
                cases e; rw [h4] at h; cases h
            | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq]
              refine ⟨fun e => ?_, fun h => ?_⟩
              · subst e; exact ⟨by omega, rfl, by omega, by omega, h3, h4⟩
              · obtain ⟨_, e, _⟩ := h
                cases e; rfl
          · have h3' : (q'.epoch != st.epoch) = true := by simpa using h3
            simp only [h3', ↓reduceIte]
            refine ⟨fun h => ?_, fun h => ?_⟩
            · cases h
            · obtain ⟨_, e, _, _, h, _⟩ := h
              cases e; exact absurd h h3

/-- The answer of the gate to a body it does not admit is one of the four refusals. -/
theorem admit_error (lim : Limits) (st : Room) (body : String) (a : Answer) (h : st.admit lim body = .error a) :
    a ∈ [Answer.gone, .refused, .malformed, .tooLarge] := by
  unfold admit at h
  repeat' split at h
  all_goals first | (cases h; simp) | cases h

/-- **What the gate refuses changes nothing**: the state stays, and the answer is the gate's. -/
theorem sync_error (lim : Limits) (st : Room) (body : String) (wait : Bool) (a : Answer)
    (h : st.admit lim body = .error a) : st.sync lim body wait = (st, a) := by
  simp [sync, h]

/-- **A request that is not admitted changes nothing.** If the body is not a request, or is one
for another epoch, or one whose id and secret this epoch did not give out, then the state after
`sync` is the state before, and the answer is a refusal. -/
theorem sync_refuses (lim : Limits) (st : Room) (body : String) (wait : Bool)
    (h : ∀ q, Proto.decodeRequest body = some q → q.epoch ≠ st.epoch ∨ st.knows q.id q.secret = false) :
    (st.sync lim body wait).1 = st ∧
      (st.sync lim body wait).2 ∈ [Answer.gone, .refused, .malformed, .tooLarge] := by
  unfold sync
  split
  · next a ha => exact ⟨rfl, admit_error lim st body a ha⟩
  · next q hq =>
    obtain ⟨_, hd, _, _, he, hk⟩ := (admit_ok_iff lim st body q).1 hq
    rcases h q hd with h | h
    · exact absurd he h
    · rw [hk] at h; cases h

/-- **Too large is refused**: a body over `maxBytes`, or with more than `maxMsgs` messages, or
with more than `maxMsgBytes` bytes of messages, is not admitted. -/
theorem admit_tooLarge (lim : Limits) (st : Room) (body : String)
    (h : lim.maxBytes < body.utf8ByteSize ∨
      ∃ q, Proto.decodeRequest body = some q ∧
        (lim.maxMsgs < q.msgs.length ∨ lim.maxMsgBytes < Proto.bytes q.msgs)) :
    st.admit lim body = .error .tooLarge := by
  unfold admit
  rcases h with h | ⟨q, hd, h⟩
  · simp [h]
  · split
    · rfl
    · simp only [hd]
      split
      · rfl
      · rcases h with h | h
        · exact absurd h ‹_›
        · simp [h]

/-! ## The model a room stands for -/

/-- The model sequencer that holds the room's log. -/
def model (st : Room) : Server String := { log := st.seq.log.toList }

/-- The room's invariant: its table of sequence numbers is right for its log, it is within its
limits, and its log holds only what the gate lets in. -/
structure Inv (lim : Limits) (st : Room) : Prop where
  table : ∀ i, st.seq.next.getD i 0 = countOwn i st.seq.log.toList
  ids : st.secrets.size ≤ lim.maxIds
  log : st.seq.log.size ≤ lim.maxLog
  waiting : st.waiting ≤ lim.maxWaiting
  /-- No entry is recorded under an id this epoch has not given out (0 is never given out). -/
  fresh : ∀ j, j = 0 ∨ st.secrets.size < j → ownEntries j st.seq.log.toList = []
  /-- No entry is longer than `maxMsgBytes`. -/
  entry : ∀ e ∈ st.seq.log.toList, e.2.utf8ByteSize ≤ lim.maxMsgBytes

theorem Inv.refines {lim : Limits} {st : Room} (h : st.Inv lim) : st.seq.Refines st.model := ⟨rfl, h.table⟩

theorem slice_model (st : Room) (start n : Nat) : st.seq.slice start n = st.model.slice start n := by
  simp only [Sequencer.slice, Server.slice, model, Array.toList_extract, List.extract_eq_take_drop]
  congr 1; omega

/-- An admitted request either starts the room over, or leaves the sequencer after the request's
ops, with the epoch and the ids as they were. -/
theorem accept_cases (lim : Limits) (st : Room) (q : Proto.Request) (wait : Bool) :
    st.accept lim q wait = (st.startOver, .gone) ∨
      ((st.accept lim q wait).1.seq = q.ops.foldl Sequencer.submit st.seq ∧
        (st.accept lim q wait).1.epoch = st.epoch ∧ (st.accept lim q wait).1.secrets = st.secrets) := by
  unfold accept
  simp only
  split
  · exact .inl rfl
  · split <;> exact .inr ⟨rfl, rfl, rfl⟩

/-- **An admitted request does what the model sequencer does.** For a room with the invariant
and a request whose ops leave the log within `maxLog`: the log afterwards is the model's log
after `Server.submit` of the request's ops, in order; epoch and ids are unchanged; and the answer
is the model's slice from the request's `start`, or, only when the request may wait, that slice
is empty and fewer than `maxWaiting` requests are held, the request is held. -/
theorem accept_eq_model (lim : Limits) (st : Room) (h : st.Inv lim) (q : Proto.Request) (wait : Bool)
    (hfit : (q.ops.foldl Server.submit st.model).log.length ≤ lim.maxLog) :
    (st.accept lim q wait).1.model = q.ops.foldl Server.submit st.model ∧
    (st.accept lim q wait).1.epoch = st.epoch ∧ (st.accept lim q wait).1.secrets = st.secrets ∧
    (((st.accept lim q wait).2 =
          .entries ⟨st.epoch, q.start, (q.ops.foldl Server.submit st.model).slice q.start lim.maxReply⟩ ∧
        (st.accept lim q wait).1.waiting = st.waiting) ∨
     ((st.accept lim q wait).2 = .hold st.epoch q.start ∧ wait = true ∧
        (q.ops.foldl Server.submit st.model).slice q.start lim.maxReply = [] ∧
        st.waiting < lim.maxWaiting ∧ (st.accept lim q wait).1.waiting = st.waiting + 1)) := by
  have hr := Sequencer.refines_submits q.ops h.refines
  have hsl := Sequencer.refines_slice hr q.start lim.maxReply
  have hlen : (q.ops.foldl Sequencer.submit st.seq).log.size = (q.ops.foldl Server.submit st.model).log.length := by
    rw [← hr.log, Array.length_toList]
  have hmodel : ({ log := (q.ops.foldl Sequencer.submit st.seq).log.toList } : Server String) =
      q.ops.foldl Server.submit st.model := by rw [hr.log]
  have hn : ¬ lim.maxLog < (q.ops.foldl Sequencer.submit st.seq).log.size := by omega
  unfold accept
  simp only [hn, ↓reduceIte]
  split
  · next hc =>
    simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hc
    refine ⟨hmodel, rfl, rfl, .inr ⟨rfl, hc.1.1, ?_, hc.2, rfl⟩⟩
    rw [← hsl]; exact hc.1.2
  · exact ⟨hmodel, rfl, rfl, .inl ⟨by rw [hsl], rfl⟩⟩

/-- **At the log's limit the room starts over.** A request whose ops would make the log longer
than `maxLog` submits nothing: the room starts over, and the request is told its epoch is gone. -/
theorem accept_log_full (lim : Limits) (st : Room) (h : st.Inv lim) (q : Proto.Request) (wait : Bool)
    (hfull : lim.maxLog < (q.ops.foldl Server.submit st.model).log.length) :
    st.accept lim q wait = (st.startOver, .gone) := by
  have hr := Sequencer.refines_submits q.ops h.refines
  have hlen : (q.ops.foldl Sequencer.submit st.seq).log.size = (q.ops.foldl Server.submit st.model).log.length := by
    rw [← hr.log, Array.length_toList]
  have hp : lim.maxLog < (q.ops.foldl Sequencer.submit st.seq).log.size := by omega
  unfold accept
  simp only [hp, ↓reduceIte]

/-- A held request is answered with the model's slice, if its epoch still is the room's. -/
theorem resume_eq_model (lim : Limits) (st : Room) (start : Nat) :
    st.resume lim st.epoch start =
      ({ st with waiting := st.waiting - 1 },
       .entries ⟨st.epoch, start, st.model.slice start lim.maxReply⟩) := by
  simp [resume, slice_model]

/-! ## Join -/

/-- **Within the limit, `join` gives the next id**: one more than the ids given out, so an id no
tab has, with the given secret; the log, the epoch and the other ids' secrets stay. -/
theorem join_fresh (lim : Limits) (st : Room) (secret : Nat) (h : st.secrets.size < lim.maxIds) :
    st.join lim secret =
      ({ st with secrets := st.secrets.push secret },
       .joined ⟨st.secrets.size + 1, secret, st.epoch⟩) := by
  simp [join, h]

/-- **At the limit of ids the room starts over**: the next epoch, an empty log, and the joining
tab as its first id. -/
theorem join_full (lim : Limits) (st : Room) (secret : Nat) (h : lim.maxIds ≤ st.secrets.size) :
    st.join lim secret =
      ({ epoch := st.epoch + 1, secrets := #[secret] }, .joined ⟨1, secret, st.epoch + 1⟩) := by
  simp [join, startOver, Nat.not_lt.2 h]

/-! ## Any list of requests -/

/-- The room after a list of requests (`Room.step`, which is what the route applies). -/
def run (lim : Limits) (st : Room) (rs : List Req) : Room := rs.foldl (fun st r => (st.step lim r).1) st

/-- What a request's ops can put into a log: under another id nothing. -/
theorem foldl_submit_ownEntries {μ : Type} (ops : List (Op μ)) (sq : Sequencer μ) (j : Nat)
    (h : ∀ op ∈ ops, op.client ≠ j) :
    ownEntries j (ops.foldl Sequencer.submit sq).log.toList = ownEntries j sq.log.toList := by
  induction ops generalizing sq with
  | nil => rfl
  | cons op ops ih =>
    rw [List.foldl_cons, ih _ fun o ho => h o (List.mem_cons_of_mem _ ho)]
    unfold Sequencer.submit
    split
    · have := h op (List.mem_cons_self ..)
      simp [ownEntries, this]
    · rfl

/-- And every new entry is one of the ops, with its message. -/
theorem mem_foldl_submit {μ : Type} (ops : List (Op μ)) (sq : Sequencer μ) (e : Nat × μ)
    (h : e ∈ (ops.foldl Sequencer.submit sq).log.toList) : e ∈ sq.log.toList ∨ ∃ op ∈ ops, e.2 = op.msg := by
  induction ops generalizing sq with
  | nil => exact .inl h
  | cons op ops ih =>
    rcases ih _ h with h | ⟨o, ho, he⟩
    · unfold Sequencer.submit at h
      split at h
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at h
        rcases h with h | rfl
        · exact .inl h
        · exact .inr ⟨op, List.mem_cons_self .., rfl⟩
      · exact .inl h
    · exact .inr ⟨o, List.mem_cons_of_mem _ ho, he⟩

theorem ops_client (q : Proto.Request) : ∀ op ∈ q.ops, op.client = q.id := by
  intro op hop
  simp only [Proto.Request.ops, List.mem_map] at hop
  obtain ⟨_, _, rfl⟩ := hop
  rfl

theorem ops_msg (q : Proto.Request) : ∀ op ∈ q.ops, op.msg ∈ q.msgs := by
  intro op hop
  simp only [Proto.Request.ops, List.mem_map] at hop
  obtain ⟨⟨m, k⟩, hmem, rfl⟩ := hop
  exact List.fst_mem_of_mem_zipIdx hmem

theorem le_bytes {m : String} {ms : List String} (h : m ∈ ms) : m.utf8ByteSize ≤ Proto.bytes ms := by
  induction ms with
  | nil => cases h
  | cons x xs ih =>
    simp only [Proto.bytes, List.map_cons, List.sum_cons] at ih ⊢
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem inv_startOver (lim : Limits) (st : Room) : st.startOver.Inv lim :=
  ⟨fun i => by simp [startOver, countOwn, ownEntries], Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
   fun j _ => by simp [startOver, ownEntries], fun e he => by simp [startOver] at he⟩

/-- One request keeps the invariant. -/
theorem inv_step (lim : Limits) (hids : 0 < lim.maxIds) (st : Room) (h : st.Inv lim) (r : Req) :
    (st.step lim r).1.Inv lim := by
  cases r with
  | join secret =>
    simp only [step]
    by_cases hlt : st.secrets.size < lim.maxIds
    · rw [join_fresh lim st secret hlt]
      exact ⟨h.table, by simp; omega, h.log, h.waiting,
        fun j hj => h.fresh j (by simp only [Array.size_push] at hj; omega), h.entry⟩
    · rw [join_full lim st secret (by omega)]
      exact ⟨fun i => by simp [countOwn, ownEntries], by simp; omega, Nat.zero_le _, Nat.zero_le _,
        fun j _ => by simp [ownEntries], fun e he => by simp at he⟩
  | sync body wait =>
    simp only [step, sync]
    split
    · exact h
    · next q hq =>
      by_cases hfit : (q.ops.foldl Server.submit st.model).log.length ≤ lim.maxLog
      · obtain ⟨hm, _, hs, hw⟩ := accept_eq_model lim st h q wait hfit
        obtain ⟨_, _, _, hbytes, _, hk⟩ := (admit_ok_iff lim st body q).1 hq
        have hk' := (knows_iff st q.id q.secret).1 hk
        have hr := Sequencer.refines_submits q.ops h.refines
        have hseq : (st.accept lim q wait).1.seq = q.ops.foldl Sequencer.submit st.seq := by
          rcases accept_cases lim st q wait with hc | hc
          · have := congrArg (·.1.epoch) hc
            simp only [startOver] at this
            omega
          · exact hc.1
        refine ⟨?_, by rw [hs]; exact h.ids, ?_, ?_, ?_, ?_⟩
        · intro i; rw [hseq, hr.next i, hr.log]
        · rw [hseq, ← Array.length_toList, hr.log]; exact hfit
        · rcases hw with ⟨_, hw⟩ | ⟨_, _, _, hlt, hw⟩ <;> rw [hw]
          · exact h.waiting
          · omega
        · -- the request's id has been given out, so it is not `j`
          intro j hj
          rw [hs] at hj
          have hlt : q.id - 1 < st.secrets.size := by
            rcases Nat.lt_or_ge (q.id - 1) st.secrets.size with h' | h'
            · exact h'
            · have := hk'.2; rw [Array.getElem?_eq_none h'] at this; cases this
          have hne : q.id ≠ j := by have := hk'.1; omega
          rw [hseq, foldl_submit_ownEntries q.ops st.seq j fun op hop => by rw [ops_client q op hop]; exact hne]
          exact h.fresh j hj
        · -- a new entry is a message of the request, which the gate measured
          intro e he
          rw [hseq] at he
          rcases mem_foldl_submit q.ops st.seq e he with he | ⟨op, hop, hm⟩
          · exact h.entry e he
          · rw [hm]; exact Nat.le_trans (le_bytes (ops_msg q op hop)) hbytes
      · rw [accept_log_full lim st h q wait (by omega)]
        exact inv_startOver lim st
  | resume epoch start =>
    simp only [step, resume]
    split
    · exact h
    · exact ⟨h.table, h.ids, h.log, by have := h.waiting; simp only; omega, h.fresh, h.entry⟩

/-- **A room stays within its limits.** From a new room, after every list of requests, whatever
their bodies: the log has at most `maxLog` entries, at most `maxIds` ids are given out, at most
`maxWaiting` requests are held, the table of sequence numbers is right for the log, the log holds
nothing under an id that has not been given out, and no entry is longer than `maxMsgBytes`. -/
theorem inv_run (lim : Limits) (hids : 0 < lim.maxIds) (epoch : Nat) (rs : List Req) :
    (run lim { epoch } rs).Inv lim := by
  suffices ∀ st : Room, st.Inv lim → (run lim st rs).Inv lim from
    this _ ⟨fun i => by simp [countOwn, ownEntries], Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
      fun j _ => by simp [ownEntries], fun e he => by simp at he⟩
  induction rs with
  | nil => intro st h; exact h
  | cons r rs ih => intro st h; exact ih _ (inv_step lim hids st h r)

/-- One request leaves the epoch as it is or starts the room over under the next one. -/
theorem epoch_step (lim : Limits) (st : Room) (r : Req) :
    (st.step lim r).1.epoch = st.epoch ∨ (st.step lim r).1 = { epoch := st.epoch + 1 } ∨
      ∃ secret, (st.step lim r).1 = { epoch := st.epoch + 1, secrets := #[secret] } := by
  cases r with
  | join secret =>
    simp only [step]
    by_cases hlt : st.secrets.size < lim.maxIds
    · rw [join_fresh lim st secret hlt]; exact .inl rfl
    · rw [join_full lim st secret (by omega)]; exact .inr (.inr ⟨secret, rfl⟩)
  | sync body wait =>
    simp only [step, sync]
    split
    · exact .inl rfl
    · next q _ =>
      rcases accept_cases lim st q wait with hc | hc
      · rw [hc]; exact .inr (.inl rfl)
      · exact .inl hc.2.1
  | resume epoch start =>
    simp only [step, resume]
    split <;> exact .inl rfl

theorem epoch_le_step (lim : Limits) (st : Room) (r : Req) : st.epoch ≤ (st.step lim r).1.epoch := by
  rcases epoch_step lim st r with h | h | ⟨_, h⟩ <;> rw [h] <;> simp

/-- **The epoch never goes down**, whatever the requests. So an epoch that is over does not come
back: with `sync_refuses`, a request made for it never changes the room again. -/
theorem epoch_le_run (lim : Limits) (st : Room) (rs : List Req) : st.epoch ≤ (run lim st rs).epoch := by
  induction rs generalizing st with
  | nil => exact Nat.le_refl _
  | cons r rs ih => exact Nat.le_trans (epoch_le_step lim st r) (ih _)

/-! ## The secret -/

/-- The request carries the secret `secret` under id `j`: a sync request whose body is a request
with that id and that secret. -/
def Req.Carries (j secret : Nat) : Req → Prop
  | .sync body _ => ∃ q, Proto.decodeRequest body = some q ∧ q.id = j ∧ q.secret = secret
  | _ => False

/-- **Without the secret of id `j`, a request leaves `j`'s entries alone.** Let `secret` be the
secret of id `j`. A request that does not carry it under id `j` (a join, a resume, a sync request
with any other body) either starts the room over, or leaves the entries under id `j` exactly as
they are and leaves `j` its secret. -/
theorem step_spares (lim : Limits) (st : Room) (r : Req) (j secret : Nat)
    (hj : st.knows j secret = true) (hr : ¬ r.Carries j secret)
    (he : (st.step lim r).1.epoch = st.epoch) :
    ownEntries j (st.step lim r).1.seq.log.toList = ownEntries j st.seq.log.toList ∧
      (st.step lim r).1.knows j secret = true := by
  have hj' := (knows_iff st j secret).1 hj
  cases r with
  | join s =>
    simp only [step] at he ⊢
    by_cases hlt : st.secrets.size < lim.maxIds
    · rw [join_fresh lim st s hlt]
      refine ⟨rfl, (knows_iff _ j secret).2 ⟨hj'.1, ?_⟩⟩
      have hsome := hj'.2
      have hlt' : j - 1 < st.secrets.size := by
        rcases Nat.lt_or_ge (j - 1) st.secrets.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hsome; cases hsome
      have hne : j - 1 ≠ st.secrets.size := by omega
      simp only [Array.getElem?_push, hsome, hne, ↓reduceIte]
    · rw [join_full lim st s (by omega)] at he
      simp at he
  | sync body wait =>
    simp only [step, sync] at he ⊢
    split at he
    · exact ⟨rfl, hj⟩
    · next q hq =>
      obtain ⟨_, hd, _, _, _, hk⟩ := (admit_ok_iff lim st body q).1 hq
      have hne : q.id ≠ j := by
        intro e
        apply hr
        refine ⟨q, hd, e, ?_⟩
        have h1 := ((knows_iff st q.id q.secret).1 hk).2
        rw [e, hj'.2] at h1
        exact (Option.some.inj h1).symm
      have hown := foldl_submit_ownEntries q.ops st.seq j fun op hop => by rw [ops_client q op hop]; exact hne
      rcases accept_cases lim st q wait with h | ⟨hseq, _, hsec⟩
      · rw [h] at he
        simp [startOver] at he
      · rw [hseq]
        exact ⟨hown, (knows_iff _ j secret).2 ⟨hj'.1, by rw [hsec]; exact hj'.2⟩⟩
  | resume epoch start =>
    simp only [step, resume]
    split
    · exact ⟨rfl, hj⟩
    · exact ⟨rfl, hj⟩

/-- **For as long as the epoch lasts**, no list of requests that do not carry the secret of id
`j` changes the entries under id `j`, or `j`'s secret. -/
theorem run_spares (lim : Limits) (rs : List Req) (st : Room) (j secret : Nat)
    (hj : st.knows j secret = true) (hrs : ∀ r ∈ rs, ¬ r.Carries j secret)
    (he : (run lim st rs).epoch = st.epoch) :
    ownEntries j (run lim st rs).seq.log.toList = ownEntries j st.seq.log.toList ∧
      (run lim st rs).knows j secret = true := by
  induction rs generalizing st with
  | nil => exact ⟨rfl, hj⟩
  | cons r rs ih =>
    have h1 : (st.step lim r).1.epoch = st.epoch := by
      have a := epoch_le_step lim st r
      have b := epoch_le_run lim (st.step lim r).1 rs
      have c : (run lim (st.step lim r).1 rs).epoch = st.epoch := he
      omega
    obtain ⟨hown, hk⟩ := step_spares lim st r j secret hj (hrs r (List.mem_cons_self ..)) h1
    obtain ⟨hown', hk'⟩ := ih (st.step lim r).1 hk (fun r' hr' => hrs r' (List.mem_cons_of_mem _ hr'))
      (by show (run lim (st.step lim r).1 rs).epoch = _; rw [h1]; exact he)
    exact ⟨hown'.trans hown, hk'⟩

/-! ## The other limits -/

/-- **No answer carries more than `maxReply` entries.** -/
theorem entries_le (lim : Limits) (st : Room) (r : Req) (rep : Proto.Reply)
    (h : (st.step lim r).2 = .entries rep) : rep.entries.length ≤ lim.maxReply := by
  have hs : ∀ (sq : Sequencer String) (start : Nat), (sq.slice start lim.maxReply).length ≤ lim.maxReply := by
    intro sq start
    simp only [Sequencer.slice, Array.length_toList, Array.size_extract]
    omega
  cases r with
  | join secret => simp [step, join] at h
  | sync body wait =>
    simp only [step, sync] at h
    split at h
    · next a ha =>
      have := admit_error lim st body a ha
      simp only at h
      subst h
      simp at this
    · unfold accept at h
      simp only at h
      repeat' split at h
      all_goals first | (cases h; done) | (simp only [Answer.entries.injEq] at h; subst h; exact hs _ _)
  | resume epoch start =>
    simp only [step, resume] at h
    split at h
    · cases h
    · simp only [Answer.entries.injEq] at h; subst h; exact hs _ _

/-- **Beyond the cap a request is answered at once**: with `maxWaiting` requests held, no sync
request is held, whatever its body. -/
theorem sync_not_hold (lim : Limits) (st : Room) (body : String) (wait : Bool)
    (h : lim.maxWaiting ≤ st.waiting) (epoch start : Nat) : (st.sync lim body wait).2 ≠ .hold epoch start := by
  unfold sync
  split
  · next a ha =>
    have := admit_error lim st body a ha
    intro e; simp only at e; subst e; simp at this
  · unfold accept
    simp only
    repeat' split
    all_goals first | (intro e; cases e; done) | (rename_i hc; simp at hc; omega)

/-! ## Axiom audit (checked on every build) -/

/-- info: 'LeanUI.Sync.Room.admit_ok_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms admit_ok_iff
/-- info: 'LeanUI.Sync.Room.sync_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sync_error
/-- info: 'LeanUI.Sync.Room.sync_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sync_refuses
/-- info: 'LeanUI.Sync.Room.admit_tooLarge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms admit_tooLarge
/-- info: 'LeanUI.Sync.Room.accept_eq_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accept_eq_model
/-- info: 'LeanUI.Sync.Room.accept_log_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms accept_log_full
/-- info: 'LeanUI.Sync.Room.resume_eq_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resume_eq_model
/-- info: 'LeanUI.Sync.Room.join_fresh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join_fresh
/-- info: 'LeanUI.Sync.Room.join_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms join_full
/-- info: 'LeanUI.Sync.Room.step_spares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms step_spares
/-- info: 'LeanUI.Sync.Room.run_spares' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_spares
/-- info: 'LeanUI.Sync.Room.entries_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms entries_le
/-- info: 'LeanUI.Sync.Room.sync_not_hold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sync_not_hold
/-- info: 'LeanUI.Sync.Room.inv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms inv_run
/-- info: 'LeanUI.Sync.Room.epoch_le_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms epoch_le_run

end Room
end LeanUI.Sync
