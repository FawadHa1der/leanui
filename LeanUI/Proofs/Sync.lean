module
public import LeanUI.Sync
/-!
# Shared state by replay, machine-checked

Theorems about the definitions of `LeanUI.Sync`, for every `Machine` (every app) and every
schedule. No `sorry`, and only the standard axioms: the `#guard_msgs` blocks at the end check
that, on every `lake build`, for each theorem this header names and so for everything their
proofs use.

**The model.** `Sys` is a sequencer (`Server`), clients indexed by id, and a ghost record `sent`
of what each user did. A schedule is any list of events (`Ev`):

* `act i m`: user `i` does `m`; it shows on `i`'s screen at once;
* `deliver i k`: the network hands the sequencer the op with id `i`, sequence number `k` and the
  `k`-th message user `i` did: any such op, any number of times, in any order. Never delivering
  it is a schedule too. When id `i` is client `i`'s alone, every op client `i` has to send is one
  of these (`Sys.Own.outbox_genuine`); so are the ops that are confirmed and no longer in its
  outbox;
* `reply i start n`: client `i` receives entries `start, …, start + n - 1` of the log: any slice,
  at any time. A reply computed from an earlier, shorter log is such a slice (`stale_slice`), so
  stale, overlapping, repeated and reordered replies are schedules;
* `inject op`: something that is not client `op.client` hands the sequencer an op under that id,
  with any sequence number and any message. This is a tab that does not run this code, or does
  not run it as written. `OwnId i evs` says that the schedule has no injection under id `i`:
  id `i` is client `i`'s alone, and the other ids may be used for anything.

**Proved, for every schedule that starts from `Sys.init`, injections under any id included:**

* `Sys.inv_run`: the invariant `Sys.Inv` holds: every client has replayed a prefix of the log.
* `Sys.screen_eq_run`: what client `i` shows is the machine run from `init` over the log prefix
  it has received followed by its own unconfirmed messages, each with sender `i`.
* `Sys.screen_inv`: so a property proved for every list of (sender, message) entries holds on
  every screen: optimistic, stale or caught up.
* `Sys.agree`: two clients that have received the whole log and have nothing pending show the
  same state: the replay of the log.
* `wire_run`, `wire_inv`, `Sys.wire_screen_inv`: the same over a log of strings. Strings that do
  not decode are skipped, so a property of the typed machine proved for every list of entries
  holds for the machine tabs run (`Machine.wire`) over every list of (sender, string) entries,
  malformed ones included, and so on every screen of a system whose log holds strings.

**Proved for client `i`, for every schedule in which id `i` is client `i`'s alone** (`OwnId`),
whatever is injected under the other ids:

* `Sys.own_run`: the invariant `Sys.Own` holds for `i`.
* `Sys.log_once_in_order`: the entries the log holds under id `i` are the first messages user
  `i` did, each once, in the order they were done. A message that was never delivered is not
  among them: this says what the log holds, not that a message arrives.
* `Sys.nothing_lost`: nothing user `i` did is lost or doubled on `i`'s own screen: `i`'s messages
  in the log prefix it has received, followed by its pending messages, are exactly what `i` did,
  in order. This is about the screen and the log: it does not say that a pending message is ever
  delivered, nor that a message had the effect its user meant.
* `Sys.can_converge`: from every state such a schedule reaches, a state in which every listed
  client is caught up with nothing pending can be reached with no new user action and no
  injection (deliver the outstanding ops, then one reply each). This is possibility, not a
  promise of delivery: the theorem exhibits a schedule, and nothing here says that a network
  follows it.

`Server.submit_ownEntries_of_ne` is what the second list rests on: an op submitted under one id,
whatever it carries, leaves every other id's entries as they were. So a tab cannot act as another
tab by what it submits under its own id. That an op under id `i` really comes from tab `i` is
the hypothesis `OwnId i`. In a deployment that is the server's check of the tab's secret
(`LeanUI.Sync.Room`; `LeanUI.Proofs.SyncRoom` proves that nothing is recorded under an id before
it is given out, and that, for as long as the epoch lasts, a request without the secret of id `i`
leaves the entries under id `i` as they are), together with the secret staying secret, which no
proof covers.

`Machine.run_inv` is the induction every app's rule needs: a property that holds at `init` and
that every step keeps holds after every list of entries.

**Assumed by the model, not proved.** These are about the system around the proved functions:

* for the second list: nothing but client `i` submits under id `i` (`OwnId i`);
* there is one log, it only grows and is never lost, and every reply is a slice of it;
* a client's state changes only through `Client.act` and `Client.receive`;
* every client, and whoever checks a replay, runs the same `step`, and it computes the same
  function everywhere.

`LeanUI.Proofs.SyncApp` proves the per-screen rule for the real `Program` without these
assumptions; agreement between tabs and "nothing is lost" keep them.
-/
@[expose] public section
namespace LeanUI.Sync

variable {σ μ : Type}

/-! ## Runs -/

@[simp] theorem Machine.run_nil (M : Machine σ μ) (s : σ) : M.run s [] = s := rfl
@[simp] theorem Machine.run_cons (M : Machine σ μ) (s : σ) (e : Nat × μ) (es : List (Nat × μ)) :
    M.run s (e :: es) = M.run (M.step e.1 e.2 s) es := rfl
theorem Machine.run_append (M : Machine σ μ) (s : σ) (as bs : List (Nat × μ)) :
    M.run s (as ++ bs) = M.run (M.run s as) bs := by simp [Machine.run, List.foldl_append]

/-- **The induction an app's rule needs.** A property that holds of `init` and that every step
keeps, whoever the sender and whatever the message, holds after every list of entries. -/
theorem Machine.run_inv (M : Machine σ μ) (P : σ → Prop) (h0 : P M.init)
    (hstep : ∀ who m s, P s → P (M.step who m s)) (es : List (Nat × μ)) : P (M.run M.init es) := by
  suffices ∀ s, P s → P (M.run s es) from this _ h0
  induction es with
  | nil => intro s h; exact h
  | cons e rest ih => intro s h; exact ih _ (hstep e.1 e.2 s h)

/-! ## Logs -/

/-- The messages of a log, without their senders. -/
def msgs (l : List (Nat × μ)) : List μ := l.map (·.2)

theorem ownEntries_append (i : Nat) (a b : List (Nat × μ)) :
    ownEntries i (a ++ b) = ownEntries i a ++ ownEntries i b := by
  simp [ownEntries, List.filter_append]

theorem countOwn_append (i : Nat) (a b : List (Nat × μ)) : countOwn i (a ++ b) = countOwn i a + countOwn i b := by
  simp [countOwn, ownEntries_append]

theorem ownEntries_singleton_self (i : Nat) (m : μ) : ownEntries i [(i, m)] = [(i, m)] := by
  simp [ownEntries]

theorem ownEntries_singleton_of_ne {i : Nat} {e : Nat × μ} (h : e.1 ≠ i) : ownEntries i [e] = [] := by
  simp [ownEntries, h]

theorem countOwn_take_le (i : Nat) (l : List (Nat × μ)) (n : Nat) : countOwn i (l.take n) ≤ countOwn i l := by
  have := countOwn_append i (l.take n) (l.drop n)
  rw [List.take_append_drop] at this
  omega

theorem ownEntries_take_prefix (i : Nat) (l : List (Nat × μ)) (n : Nat) :
    ownEntries i (l.take n) = (ownEntries i l).take (countOwn i (l.take n)) := by
  have h : ownEntries i (l.take n) <+: ownEntries i l := (List.take_prefix n l).filter _
  exact List.prefix_iff_eq_take.1 h

/-! ## The sequencer -/

/-- **An op touches only its own sender's entries.** An op submitted under one id, whatever its
sequence number and message, leaves every other id's entries as they were. -/
theorem Server.submit_ownEntries_of_ne (sv : Server μ) (op : Op μ) (i : Nat) (h : op.client ≠ i) :
    ownEntries i (sv.submit op).log = ownEntries i sv.log := by
  unfold Server.submit
  split
  · show ownEntries i (sv.log ++ [(op.client, op.msg)]) = _
    rw [ownEntries_append, ownEntries_singleton_of_ne (e := (op.client, op.msg)) h, List.append_nil]
  · rfl

/-- The log only grows: a submission appends its message, with its sender's id, or changes
nothing. -/
theorem Server.submit_log (sv : Server μ) (op : Op μ) :
    (sv.submit op).log = sv.log ∨ (sv.submit op).log = sv.log ++ [(op.client, op.msg)] := by
  unfold Server.submit
  split
  · exact .inr rfl
  · exact .inl rfl

/-! ## One client against a log -/

/-- What ties a client to a log whatever anyone submits: it has replayed a prefix of it. -/
structure Client.Follows (M : Machine σ μ) (log : List (Nat × μ)) (c : Client σ μ) : Prop where
  seen_le : c.seen ≤ log.length
  confirmed : c.confirmed = M.run M.init (log.take c.seen)

/-- What ties a client to a log and to what its user did, as long as the entries under its id are
its own. `sent` is a ghost: everything this client's user ever did, in order. -/
structure Client.Inv (M : Machine σ μ) (log : List (Nat × μ)) (sent : List μ) (c : Client σ μ) : Prop
    extends Client.Follows M log c where
  acked : c.acked = countOwn c.id (log.take c.seen)
  pending : c.pending = sent.drop c.acked

theorem Client.receive_id (M : Machine σ μ) (c : Client σ μ) (start : Nat) (es : List (Nat × μ)) :
    (c.receive M start es).id = c.id := by
  unfold Client.receive; split <;> rfl

/-- A reply from exactly where the client is. -/
theorem Client.receive_seen (M : Machine σ μ) (c : Client σ μ) (es : List (Nat × μ)) :
    c.receive M c.seen es =
      { c with confirmed := M.run c.confirmed es, seen := c.seen + es.length,
               acked := c.acked + countOwn c.id es, pending := c.pending.drop (countOwn c.id es) } := by
  simp [Client.receive]

/-- **Any slice is a slice from where the client is.** Whatever slice of the log a reply carries
(stale, overlapping, leaving a gap), receiving it is receiving the next `k` entries of the log
for some `k`: none, if it leaves a gap or brings nothing new. -/
theorem Client.receive_slice (M : Machine σ μ) (log : List (Nat × μ)) (c : Client σ μ) (start n : Nat) :
    ∃ k, c.receive M start ((log.drop start).take n) = c.receive M c.seen ((log.drop c.seen).take k) := by
  by_cases hle : start ≤ c.seen
  · refine ⟨n - (c.seen - start), ?_⟩
    have hfresh : ((log.drop start).take n).drop (c.seen - start)
        = (log.drop c.seen).take (n - (c.seen - start)) := by
      rw [List.drop_take, List.drop_drop]
      congr 2; omega
    simp [Client.receive, hle, hfresh]
  · refine ⟨0, ?_⟩
    simp [Client.receive, hle, countOwn, ownEntries]

theorem take_add_slice {α : Type} (log : List α) (s k : Nat) :
    log.take (s + ((log.drop s).take k).length) = log.take s ++ (log.drop s).take k := by
  rw [List.take_add]; congr 1; simp

/-- **Receive follows the log, for every slice.** Whatever slice of the log a reply carries and
whatever the client already has, its confirmed state stays the replay of a prefix of the log. -/
theorem Client.follows_receive (M : Machine σ μ) (log : List (Nat × μ)) (c : Client σ μ)
    (h : c.Follows M log) (start n : Nat) : (c.receive M start ((log.drop start).take n)).Follows M log := by
  obtain ⟨k, hk⟩ := Client.receive_slice M log c start n
  rw [hk, Client.receive_seen]
  refine ⟨?_, ?_⟩
  · show c.seen + ((log.drop c.seen).take k).length ≤ log.length
    have := h.seen_le
    simp only [List.length_take, List.length_drop]; omega
  · show M.run c.confirmed ((log.drop c.seen).take k) =
      M.run M.init (log.take (c.seen + ((log.drop c.seen).take k).length))
    rw [take_add_slice, Machine.run_append, h.confirmed]

/-- **Receive is safe for every slice.** The client also keeps count of its own entries, and its
pending messages stay what its user did and the log has not confirmed. -/
theorem Client.inv_receive (M : Machine σ μ) (log : List (Nat × μ)) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M log sent) (start n : Nat) : (c.receive M start ((log.drop start).take n)).Inv M log sent := by
  have hf := Client.follows_receive M log c h.toFollows start n
  obtain ⟨k, hk⟩ := Client.receive_slice M log c start n
  rw [hk] at hf ⊢
  rw [Client.receive_seen] at hf ⊢
  refine ⟨hf, ?_, ?_⟩
  · show c.acked + countOwn c.id ((log.drop c.seen).take k) =
      countOwn c.id (log.take (c.seen + ((log.drop c.seen).take k).length))
    rw [take_add_slice, countOwn_append, h.acked]
  · show c.pending.drop (countOwn c.id ((log.drop c.seen).take k)) =
      sent.drop (c.acked + countOwn c.id ((log.drop c.seen).take k))
    rw [h.pending, List.drop_drop]

theorem Client.inv_act (M : Machine σ μ) (log : List (Nat × μ)) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M log sent) (hs : c.acked ≤ sent.length) (m : μ) :
    (c.act m).Inv M log (sent ++ [m]) := by
  refine ⟨⟨h.seen_le, h.confirmed⟩, h.acked, ?_⟩
  show c.pending ++ [m] = (sent ++ [m]).drop c.acked
  rw [List.drop_append_of_le_length hs, h.pending]

/-- The log may grow behind a client's back. -/
theorem Client.follows_log_append (M : Machine σ μ) (log extra : List (Nat × μ)) (c : Client σ μ)
    (h : c.Follows M log) : c.Follows M (log ++ extra) := by
  have hle := h.seen_le
  refine ⟨by simp; omega, ?_⟩
  rw [List.take_append_of_le_length hle]; exact h.confirmed

theorem Client.inv_log_append (M : Machine σ μ) (log extra : List (Nat × μ)) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M log sent) : c.Inv M (log ++ extra) sent := by
  refine ⟨Client.follows_log_append M log extra c h.toFollows, ?_, h.pending⟩
  rw [List.take_append_of_le_length h.seen_le]; exact h.acked

/-- So may a submission be made behind its back, whoever makes it. -/
theorem Client.follows_submit (M : Machine σ μ) (sv : Server μ) (op : Op μ) (c : Client σ μ)
    (h : c.Follows M sv.log) : c.Follows M (sv.submit op).log := by
  rcases sv.submit_log op with e | e <;> rw [e]
  · exact h
  · exact Client.follows_log_append M _ _ _ h

theorem Client.inv_submit (M : Machine σ μ) (sv : Server μ) (op : Op μ) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M sv.log sent) : c.Inv M (sv.submit op).log sent := by
  rcases sv.submit_log op with e | e <;> rw [e]
  · exact h
  · exact Client.inv_log_append M _ _ _ _ h

theorem Client.view_eq_run (M : Machine σ μ) (log : List (Nat × μ)) (c : Client σ μ) (h : c.Follows M log) :
    c.view M = M.run M.init (log.take c.seen ++ c.pending.map fun m => (c.id, m)) := by
  simp [Client.view, h.confirmed, Machine.run_append]

/-! ## The whole system under any schedule -/

/-- `f` with its value at `i` replaced by `a`. -/
def upd {α : Type} (f : Nat → α) (i : Nat) (a : α) : Nat → α := fun j => if j = i then a else f j
@[simp] theorem upd_same {α : Type} (f : Nat → α) (i : Nat) (a : α) : upd f i a i = a := by simp [upd]
theorem upd_ne {α : Type} (f : Nat → α) {i j : Nat} (h : j ≠ i) (a : α) : upd f i a j = f j := by simp [upd, h]

/-- The whole system: one sequencer, a client for every id, and what each user did. -/
structure Sys (σ μ : Type) where
  server : Server μ := {}
  clients : Nat → Client σ μ
  /-- Ghost: everything user `i` ever did, in order. Only `Ev.deliver` reads it, to name the op
  that is delivered. `Sys.Own.outbox_genuine` shows that this is an op client `i` holds, as long
  as id `i` is client `i`'s alone. -/
  sent : Nat → List μ := fun _ => []

/-- An empty log; nobody has received or done anything. -/
def Sys.init (M : Machine σ μ) : Sys σ μ := { clients := fun i => Client.new M i }

/-- What can happen. A schedule is any list of these. -/
inductive Ev (μ : Type) where
  /-- User `i` does `m`: it shows on `i`'s screen at once. -/
  | act (i : Nat) (m : μ)
  /-- The network hands the sequencer the op with id `i`, sequence number `k` and the `k`-th
  message user `i` did (if there is one): any such op, any number of times, in any order. Never
  delivering it is a schedule too. With `OwnId i`, every op client `i` has to send is one of
  these (`Sys.Own.outbox_genuine`), and so are the ops that are confirmed already; in a schedule
  that also injects ops under id `i`, the event still delivers this op, which client `i` may then
  hold under another number. -/
  | deliver (i k : Nat)
  /-- Client `i` receives entries `start, …, start + n - 1` of the log. A reply computed from an
  earlier log is such a slice of the current one (`stale_slice`). -/
  | reply (i start n : Nat)
  /-- Something that is not client `op.client` hands the sequencer an op under that id: any
  sequence number, any message. With ids that a server checks, this is a tab that misbehaves
  under its own id; `OwnId i` says that it never happens under id `i`. -/
  | inject (op : Op μ)

def Sys.step (M : Machine σ μ) (s : Sys σ μ) : Ev μ → Sys σ μ
  | .act i m => { s with clients := upd s.clients i ((s.clients i).act m), sent := upd s.sent i (s.sent i ++ [m]) }
  | .deliver i k =>
    match (s.sent i)[k]? with
    | some m => { s with server := s.server.submit ⟨i, k, m⟩ }
    | none => s
  | .reply i start n => { s with clients := upd s.clients i ((s.clients i).receive M start (s.server.slice start n)) }
  | .inject op => { s with server := s.server.submit op }

def Sys.run (M : Machine σ μ) (s : Sys σ μ) (evs : List (Ev μ)) : Sys σ μ := evs.foldl (Sys.step M) s

theorem Sys.run_cons (M : Machine σ μ) (s : Sys σ μ) (e : Ev μ) (evs : List (Ev μ)) :
    Sys.run M s (e :: evs) = Sys.run M (s.step M e) evs := rfl

theorem Sys.run_append (M : Machine σ μ) (s : Sys σ μ) (as bs : List (Ev μ)) :
    Sys.run M s (as ++ bs) = Sys.run M (Sys.run M s as) bs := by simp [Sys.run, List.foldl_append]

/-- The event is not a submission under id `i` by something else than client `i`. -/
def Ev.Spares (i : Nat) : Ev μ → Prop
  | .inject op => op.client ≠ i
  | _ => True

/-- **Id `i` is client `i`'s alone** in this schedule: no injected op carries it. What other ids
are used for is not restricted. -/
def OwnId (i : Nat) (evs : List (Ev μ)) : Prop := ∀ e ∈ evs, e.Spares i

theorem OwnId.append {i : Nat} {as bs : List (Ev μ)} (ha : OwnId i as) (hb : OwnId i bs) : OwnId i (as ++ bs) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact ha e h
  · exact hb e h

/-- A reply computed from an earlier, shorter log is a slice of the current log. -/
theorem stale_slice (log : List (Nat × μ)) (len start n : Nat) :
    ((log.take len).drop start).take n = (log.drop start).take (min n (len - start)) := by
  rw [List.drop_take, List.take_take]

/-- So a reply that was computed when the log had only `len` entries, and arrives now, is an
`Ev.reply` (with a smaller `n`): late replies are schedules too. -/
theorem Sys.step_stale_reply (M : Machine σ μ) (s : Sys σ μ) (i start n len : Nat) :
    ({ s with clients := (upd s.clients i ((s.clients i).receive M start (((s.server.log.take len).drop start).take n))) } : Sys σ μ) =
      s.step M (.reply i start (min n (len - start))) := by
  simp only [Sys.step, Server.slice, stale_slice]

/-- What every schedule keeps true, whatever is injected under whatever id. -/
structure Sys.Inv (M : Machine σ μ) (s : Sys σ μ) : Prop where
  /-- Every client has replayed a prefix of the log. -/
  follows : ∀ i, (s.clients i).Follows M s.server.log
  id : ∀ i, (s.clients i).id = i

/-- What a schedule keeps true for id `i` as long as the id is client `i`'s alone (`OwnId`). -/
structure Sys.Own (M : Machine σ μ) (s : Sys σ μ) (i : Nat) : Prop where
  /-- The entries under id `i` are client `i`'s first messages, in the order it sent them. -/
  ownMsgs : msgs (ownEntries i s.server.log) = (s.sent i).take (countOwn i s.server.log)
  le : countOwn i s.server.log ≤ (s.sent i).length
  client : (s.clients i).Inv M s.server.log (s.sent i)

theorem Sys.inv_init (M : Machine σ μ) : (Sys.init M).Inv M :=
  ⟨fun _ => ⟨Nat.zero_le _, rfl⟩, fun _ => rfl⟩

theorem Sys.own_init (M : Machine σ μ) (i : Nat) : (Sys.init M).Own M i :=
  ⟨rfl, Nat.zero_le _, ⟨⟨Nat.zero_le _, rfl⟩, rfl, rfl⟩⟩

/-- A submission, whoever makes it, leaves every client following the log. -/
theorem Sys.inv_submit (M : Machine σ μ) (s : Sys σ μ) (h : s.Inv M) (op : Op μ) :
    ({ s with server := s.server.submit op } : Sys σ μ).Inv M :=
  ⟨fun i => Client.follows_submit M _ op _ (h.follows i), h.id⟩

/-- A submission under another id changes nothing of what holds for id `i`. -/
theorem Sys.own_submit_other (M : Machine σ μ) (s : Sys σ μ) (i : Nat) (ho : s.Own M i) (op : Op μ)
    (hne : op.client ≠ i) : ({ s with server := s.server.submit op } : Sys σ μ).Own M i := by
  have e := Server.submit_ownEntries_of_ne s.server op i hne
  have ec : countOwn i (s.server.submit op).log = countOwn i s.server.log := by simp only [countOwn, e]
  refine ⟨?_, ?_, Client.inv_submit M _ op _ _ ho.client⟩
  · show msgs (ownEntries i (s.server.submit op).log) = (s.sent i).take (countOwn i (s.server.submit op).log)
    rw [e, ec]; exact ho.ownMsgs
  · show countOwn i (s.server.submit op).log ≤ (s.sent i).length
    rw [ec]; exact ho.le

/-- The sequencer is handed the op with id `i`, sequence number `k` and the `k`-th message user
`i` did: appended or not, the entries under id `i` stay client `i`'s first messages, in order. -/
theorem Sys.own_submit_own (M : Machine σ μ) (s : Sys σ μ) (i k : Nat) (m : μ) (ho : s.Own M i)
    (hm : (s.sent i)[k]? = some m) : ({ s with server := s.server.submit ⟨i, k, m⟩ } : Sys σ μ).Own M i := by
  simp only [Server.submit]
  split
  · next hk =>
    have hk' : k = countOwn i s.server.log := hk
    have hlt : k < (s.sent i).length := (List.getElem?_eq_some_iff.1 hm).1
    have h1 : ownEntries i [(i, m)] = [(i, m)] := ownEntries_singleton_self i m
    have h2 : countOwn i [(i, m)] = 1 := by simp [countOwn, h1]
    refine ⟨?_, ?_, Client.inv_log_append M _ _ _ _ ho.client⟩
    · show msgs (ownEntries i (s.server.log ++ [(i, m)])) = (s.sent i).take (countOwn i (s.server.log ++ [(i, m)]))
      rw [countOwn_append, ownEntries_append, h1, h2, ← hk', List.take_add_one, hm]
      simp only [msgs, List.map_append, List.map_cons, List.map_nil, Option.toList_some]
      have := ho.ownMsgs
      rw [← hk'] at this
      simp only [msgs] at this
      rw [this]
    · show countOwn i (s.server.log ++ [(i, m)]) ≤ (s.sent i).length
      rw [countOwn_append, h2, ← hk']; omega
  · exact ho

/-- One event, whatever it is, leaves every client following the log, with its id. -/
theorem Sys.inv_step (M : Machine σ μ) (s : Sys σ μ) (h : s.Inv M) (e : Ev μ) : (s.step M e).Inv M := by
  cases e with
  | act i m =>
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show (upd s.clients i ((s.clients i).act m) j).Follows M s.server.log
      by_cases hj : j = i
      · subst hj; rw [upd_same]; exact ⟨(h.follows j).seen_le, (h.follows j).confirmed⟩
      · rw [upd_ne _ hj]; exact h.follows j
    · show (upd s.clients i ((s.clients i).act m) j).id = j
      by_cases hj : j = i
      · subst hj; rw [upd_same]; exact h.id j
      · rw [upd_ne _ hj]; exact h.id j
  | deliver i k =>
    simp only [Sys.step]
    split
    · exact Sys.inv_submit M s h _
    · exact h
  | reply i start n =>
    refine ⟨fun j => ?_, fun j => ?_⟩
    · show (upd s.clients i ((s.clients i).receive M start (s.server.slice start n)) j).Follows M s.server.log
      by_cases hj : j = i
      · subst hj; rw [upd_same]; exact Client.follows_receive M _ _ (h.follows j) start n
      · rw [upd_ne _ hj]; exact h.follows j
    · show (upd s.clients i ((s.clients i).receive M start (s.server.slice start n)) j).id = j
      by_cases hj : j = i
      · subst hj; rw [upd_same, Client.receive_id]; exact h.id j
      · rw [upd_ne _ hj]; exact h.id j
  | inject op => exact Sys.inv_submit M s h op

/-- One event that is not an injection under id `i` keeps what holds for id `i`. -/
theorem Sys.own_step (M : Machine σ μ) (s : Sys σ μ) (h : s.Inv M) (i : Nat) (ho : s.Own M i) (e : Ev μ)
    (he : e.Spares i) : (s.step M e).Own M i := by
  cases e with
  | act j m =>
    by_cases hj : i = j
    · subst hj
      refine ⟨?_, ?_, ?_⟩
      · show msgs (ownEntries i s.server.log) = (upd s.sent i (s.sent i ++ [m]) i).take (countOwn i s.server.log)
        rw [upd_same, List.take_append_of_le_length ho.le]; exact ho.ownMsgs
      · show countOwn i s.server.log ≤ (upd s.sent i (s.sent i ++ [m]) i).length
        rw [upd_same]; have := ho.le; simp; omega
      · show (upd s.clients i ((s.clients i).act m) i).Inv M s.server.log (upd s.sent i (s.sent i ++ [m]) i)
        rw [upd_same, upd_same]
        refine Client.inv_act M _ _ _ ho.client ?_ m
        rw [ho.client.acked, h.id i]
        exact Nat.le_trans (countOwn_take_le _ _ _) ho.le
    · refine ⟨?_, ?_, ?_⟩
      · show msgs (ownEntries i s.server.log) = (upd s.sent j (s.sent j ++ [m]) i).take (countOwn i s.server.log)
        rw [upd_ne _ hj]; exact ho.ownMsgs
      · show countOwn i s.server.log ≤ (upd s.sent j (s.sent j ++ [m]) i).length
        rw [upd_ne _ hj]; exact ho.le
      · show (upd s.clients j ((s.clients j).act m) i).Inv M s.server.log (upd s.sent j (s.sent j ++ [m]) i)
        rw [upd_ne _ hj, upd_ne _ hj]; exact ho.client
  | deliver j k =>
    simp only [Sys.step]
    split
    · next m hm =>
      by_cases hj : j = i
      · subst hj; exact Sys.own_submit_own M s j k m ho hm
      · exact Sys.own_submit_other M s i ho _ hj
    · exact ho
  | reply j start n =>
    refine ⟨ho.ownMsgs, ho.le, ?_⟩
    show (upd s.clients j ((s.clients j).receive M start (s.server.slice start n)) i).Inv M s.server.log (s.sent i)
    by_cases hj : i = j
    · subst hj; rw [upd_same]; exact Client.inv_receive M _ _ _ ho.client start n
    · rw [upd_ne _ hj]; exact ho.client
  | inject op => exact Sys.own_submit_other M s i ho op he

theorem Sys.inv_run' (M : Machine σ μ) (evs : List (Ev μ)) (s : Sys σ μ) (h : s.Inv M) : (Sys.run M s evs).Inv M := by
  induction evs generalizing s with
  | nil => exact h
  | cons e rest ih => exact ih _ (Sys.inv_step M s h e)

theorem Sys.own_run' (M : Machine σ μ) (evs : List (Ev μ)) (s : Sys σ μ) (h : s.Inv M) (i : Nat)
    (ho : s.Own M i) (hs : OwnId i evs) : (Sys.run M s evs).Own M i := by
  induction evs generalizing s with
  | nil => exact ho
  | cons e rest ih =>
    exact ih _ (Sys.inv_step M s h e) (Sys.own_step M s h i ho e (hs e (List.mem_cons_self ..)))
      (fun e' he' => hs e' (List.mem_cons_of_mem _ he'))

/-- **The invariant holds after every schedule**, injections under any id included: every client
has replayed a prefix of the log. -/
theorem Sys.inv_run (M : Machine σ μ) (evs : List (Ev μ)) : (Sys.run M (Sys.init M) evs).Inv M :=
  Sys.inv_run' M evs _ (Sys.inv_init M)

/-- **What holds for an id that is its client's alone**, after every schedule: whatever is
injected under other ids. -/
theorem Sys.own_run (M : Machine σ μ) (evs : List (Ev μ)) (i : Nat) (h : OwnId i evs) :
    (Sys.run M (Sys.init M) evs).Own M i :=
  Sys.own_run' M evs _ (Sys.inv_init M) i (Sys.own_init M i) h

/-! ## What follows, for every schedule -/

/-- **Every screen is a replay.** After any schedule, what client `i` shows is the machine run
from `init` over the log prefix it has received followed by its own unconfirmed messages, each
with sender `i`. No assumption on who submitted what. -/
theorem Sys.screen_eq_run (M : Machine σ μ) (evs : List (Ev μ)) (i : Nat) :
    let s := Sys.run M (Sys.init M) evs
    (s.clients i).view M =
      M.run M.init (s.server.log.take (s.clients i).seen ++ (s.clients i).pending.map fun m => (i, m)) := by
  intro s
  have h := Sys.inv_run M evs
  have := Client.view_eq_run M _ _ (h.follows i)
  rw [h.id i] at this
  exact this

/-- **App rules lift to every screen.** A property of the machine proved for every list of
(sender, message) entries holds on every client's screen after every schedule: optimistic, stale
or caught up, and whatever was injected. -/
theorem Sys.screen_inv (M : Machine σ μ) (P : σ → Prop) (hP : ∀ es, P (M.run M.init es))
    (evs : List (Ev μ)) (i : Nat) : P (((Sys.run M (Sys.init M) evs).clients i).view M) := by
  have := Sys.screen_eq_run M evs i
  simp only at this
  rw [this]; exact hP _

/-- **The log holds the first messages of each client, each once and in order.** After any
schedule in which id `i` is client `i`'s alone, the messages of the entries under id `i` are the
first messages user `i` did, in the order they were done: none twice, none out of order, none
that `i` did not send. How many of them there are is not part of this: a message that was never
delivered is not in the log. -/
theorem Sys.log_once_in_order (M : Machine σ μ) (evs : List (Ev μ)) (i : Nat) (h : OwnId i evs) :
    let s := Sys.run M (Sys.init M) evs
    msgs (ownEntries i s.server.log) = (s.sent i).take (countOwn i s.server.log) :=
  (Sys.own_run M evs i h).ownMsgs

theorem Sys.Own.nothing_lost {M : Machine σ μ} {s : Sys σ μ} {i : Nat} (h : s.Inv M) (ho : s.Own M i) :
    msgs (ownEntries i (s.server.log.take (s.clients i).seen)) ++ (s.clients i).pending = s.sent i := by
  have hc := ho.client
  have hid := h.id i
  have hacked : (s.clients i).acked = countOwn i (s.server.log.take (s.clients i).seen) := by
    rw [hc.acked, hid]
  rw [ownEntries_take_prefix, ← hacked, hc.pending]
  have h1 : msgs ((ownEntries i s.server.log).take (s.clients i).acked) = (msgs (ownEntries i s.server.log)).take (s.clients i).acked := by
    simp [msgs, List.map_take]
  have hle : (s.clients i).acked ≤ countOwn i s.server.log := by
    rw [hacked]; exact countOwn_take_le _ _ _
  rw [h1, ho.ownMsgs, List.take_take, Nat.min_eq_left hle, List.take_append_drop]

/-- **Nothing a user did is lost or doubled on their own screen.** After any schedule in which id
`i` is client `i`'s alone, user `i`'s messages in the log prefix `i` has received, followed by
`i`'s pending messages, are exactly what `i` did, in order. (Whether a pending message ever
reaches the log is not part of this.) -/
theorem Sys.nothing_lost (M : Machine σ μ) (evs : List (Ev μ)) (i : Nat) (h : OwnId i evs) :
    let s := Sys.run M (Sys.init M) evs
    msgs (ownEntries i (s.server.log.take (s.clients i).seen)) ++ (s.clients i).pending = s.sent i :=
  (Sys.own_run M evs i h).nothing_lost (Sys.inv_run M evs)

theorem Sys.Inv.caught_up {M : Machine σ μ} {s : Sys σ μ} (h : s.Inv M) (i : Nat)
    (hseen : (s.clients i).seen = s.server.log.length) (hpend : (s.clients i).pending = []) :
    (s.clients i).view M = M.run M.init s.server.log := by
  simp [Client.view, hpend, (h.follows i).confirmed, hseen]

/-- **Agreement, when caught up with nothing pending.** After any schedule, two clients that have
received the whole log and have nothing pending show the same state: the replay of the log. No
assumption on who submitted what. -/
theorem Sys.agree (M : Machine σ μ) (evs : List (Ev μ)) (i j : Nat) :
    let s := Sys.run M (Sys.init M) evs
    (s.clients i).seen = s.server.log.length → (s.clients i).pending = [] →
    (s.clients j).seen = s.server.log.length → (s.clients j).pending = [] →
    (s.clients i).view M = (s.clients j).view M ∧ (s.clients i).view M = M.run M.init s.server.log := by
  intro s hi pi hj pj
  have h := Sys.inv_run M evs
  exact ⟨(h.caught_up i hi pi).trans (h.caught_up j hj pj).symm, h.caught_up i hi pi⟩

/-- Everything a client has to send (`Client.outbox`), so every op it ever sends, is an op
`Ev.deliver` covers: under its own id, with at sequence number `k` the `k`-th message its user
did. -/
theorem Sys.Own.outbox_genuine {M : Machine σ μ} {s : Sys σ μ} {i : Nat} (h : s.Inv M) (ho : s.Own M i) :
    ∀ op ∈ (s.clients i).outbox, op.client = i ∧ (s.sent i)[op.seq]? = some op.msg := by
  intro op hop
  simp only [Client.outbox, List.mem_map] at hop
  obtain ⟨⟨m, k⟩, hmem, rfl⟩ := hop
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  simp only at hmem
  refine ⟨h.id i, ?_⟩
  rw [ho.client.pending, List.getElem?_drop] at hmem
  exact hmem

/-! ## A caught-up state can always be reached -/

/-- Delivering the next op the sequencer is waiting for from client `i` appends it. -/
theorem Sys.step_deliver_next (M : Machine σ μ) (s : Sys σ μ) (i : Nat) (m : μ)
    (hm : (s.sent i)[countOwn i s.server.log]? = some m) :
    s.step M (.deliver i (countOwn i s.server.log)) =
      { s with server := { log := s.server.log ++ [(i, m)] } } := by
  simp [Sys.step, hm, Server.submit]

/-- Client `i`'s outstanding ops can all be delivered, by deliveries alone: afterwards the log
holds everything `i` did; nobody's screen and nobody's record of actions changed, and no id lost
an entry. -/
theorem Sys.flush_one (M : Machine σ μ) (i : Nat) :
    ∀ (d : Nat) (s : Sys σ μ), s.Inv M → s.Own M i → (s.sent i).length - countOwn i s.server.log = d →
    ∃ evs : List (Ev μ), (∀ j, OwnId j evs) ∧ (Sys.run M s evs).sent = s.sent ∧
      (Sys.run M s evs).clients = s.clients ∧
      countOwn i (Sys.run M s evs).server.log = (s.sent i).length ∧
      ∀ j, countOwn j s.server.log ≤ countOwn j (Sys.run M s evs).server.log := by
  intro d
  induction d with
  | zero =>
    intro s _ ho hd
    refine ⟨[], fun _ _ he => by simp at he, rfl, rfl, ?_, fun _ => Nat.le_refl _⟩
    have := ho.le
    show countOwn i s.server.log = (s.sent i).length
    omega
  | succ d ih =>
    intro s h ho hd
    have hlt : countOwn i s.server.log < (s.sent i).length := by omega
    have hm : (s.sent i)[countOwn i s.server.log]? = some ((s.sent i)[countOwn i s.server.log]) :=
      List.getElem?_eq_getElem hlt
    have hstep := Sys.step_deliver_next M s i _ hm
    have h1 : (s.step M (.deliver i (countOwn i s.server.log))).Inv M := Sys.inv_step M s h _
    have ho1 : (s.step M (.deliver i (countOwn i s.server.log))).Own M i := Sys.own_step M s h i ho _ trivial
    generalize hs1 : s.step M (.deliver i (countOwn i s.server.log)) = s1 at hstep h1 ho1
    have hsent : s1.sent = s.sent := by rw [hstep]
    have hclients : s1.clients = s.clients := by rw [hstep]
    have hcount : ∀ j, countOwn j s.server.log ≤ countOwn j s1.server.log := by
      intro j; rw [hstep]; show _ ≤ countOwn j (s.server.log ++ _); rw [countOwn_append]; omega
    have hcounti : countOwn i s1.server.log = countOwn i s.server.log + 1 := by
      rw [hstep]; show countOwn i (s.server.log ++ _) = _; rw [countOwn_append]; simp [countOwn, ownEntries]
    obtain ⟨evs, hown, hs, hc, hfull, hmono⟩ := ih s1 h1 ho1 (by rw [hsent, hcounti]; omega)
    refine ⟨.deliver i (countOwn i s.server.log) :: evs, ?_, ?_, ?_, ?_, ?_⟩
    · intro j e he
      rcases List.mem_cons.1 he with rfl | he
      · trivial
      · exact hown j e he
    all_goals rw [Sys.run_cons, hs1]
    · rw [hs, hsent]
    · rw [hc, hclients]
    · rw [hfull, hsent]
    · intro j; exact Nat.le_trans (hcount j) (hmono j)

/-- The outstanding ops of every listed client can be delivered, by deliveries alone. -/
theorem Sys.flush_all (M : Machine σ μ) (ids : List Nat) (s : Sys σ μ) (h : s.Inv M)
    (ho : ∀ i ∈ ids, s.Own M i) :
    ∃ evs : List (Ev μ), (∀ j, OwnId j evs) ∧ (Sys.run M s evs).sent = s.sent ∧
      (Sys.run M s evs).clients = s.clients ∧
      ∀ i ∈ ids, countOwn i (Sys.run M s evs).server.log = (s.sent i).length := by
  induction ids with
  | nil => exact ⟨[], fun _ _ he => by simp at he, rfl, rfl, fun _ hi => by simp at hi⟩
  | cons i rest ih =>
    obtain ⟨evs1, hown1, hs1, hc1, hfull1⟩ := ih (fun j hj => ho j (List.mem_cons_of_mem _ hj))
    have hinv1 := Sys.inv_run' M evs1 s h
    have hoi1 := Sys.own_run' M evs1 s h i (ho i (List.mem_cons_self ..)) (hown1 i)
    obtain ⟨evs2, hown2, hs2, hc2, hfull2, hmono2⟩ := Sys.flush_one M i _ (Sys.run M s evs1) hinv1 hoi1 rfl
    refine ⟨evs1 ++ evs2, fun j => (hown1 j).append (hown2 j), ?_, ?_, ?_⟩
    all_goals rw [Sys.run_append]
    · rw [hs2, hs1]
    · rw [hc2, hc1]
    · intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hj
      · rw [hfull2, hs1]
      · have hoj2 := Sys.own_run' M evs2 _ hinv1
          j (Sys.own_run' M evs1 s h j (ho j (List.mem_cons_of_mem _ hj)) (hown1 j)) (hown2 j)
        have hle := hoj2.le
        have hge := hmono2 j
        rw [hfull1 j hj] at hge
        rw [hs2, hs1] at hle
        omega

/-- One reply with the whole log brings a client up to date. -/
theorem Sys.reply_seen (M : Machine σ μ) (s : Sys σ μ) (h : s.Inv M) (i : Nat) :
    ((s.step M (.reply i 0 s.server.log.length)).clients i).seen = s.server.log.length := by
  have hle := (h.follows i).seen_le
  simp only [Sys.step, upd_same, Client.receive, Server.slice, Nat.zero_le, ite_true, List.drop_zero, Nat.sub_zero]
  simp only [List.take_length, List.length_drop]
  omega

/-- Every listed client can receive the whole log, by replies alone: afterwards each has all of
it; the log and the record of actions did not change. -/
theorem Sys.reply_all (M : Machine σ μ) (ids : List Nat) (s : Sys σ μ) (h : s.Inv M) :
    ∃ evs : List (Ev μ), (∀ j, OwnId j evs) ∧ (Sys.run M s evs).sent = s.sent ∧
      (Sys.run M s evs).server = s.server ∧
      ∀ i ∈ ids, ((Sys.run M s evs).clients i).seen = s.server.log.length := by
  induction ids with
  | nil => exact ⟨[], fun _ _ he => by simp at he, rfl, rfl, fun _ hi => by simp at hi⟩
  | cons i rest ih =>
    obtain ⟨evs1, hown1, hs1, hsv1, hseen1⟩ := ih
    have hinv1 := Sys.inv_run' M evs1 s h
    generalize hrun : Sys.run M s evs1 = s1 at hinv1 hs1 hsv1 hseen1
    have hstep : Sys.run M s (evs1 ++ [.reply i 0 s.server.log.length]) = s1.step M (.reply i 0 s.server.log.length) := by
      rw [Sys.run_append, hrun]; rfl
    refine ⟨evs1 ++ [.reply i 0 s.server.log.length], ?_, ?_, ?_, ?_⟩
    · intro j
      refine (hown1 j).append ?_
      intro e he
      rw [List.mem_singleton.1 he]; trivial
    all_goals rw [hstep]
    · exact hs1
    · exact hsv1
    · intro j hj
      by_cases hji : j = i
      · subst hji
        have := Sys.reply_seen M s1 hinv1 j
        rw [hsv1] at this
        exact this
      · simp only [List.mem_cons] at hj
        rcases hj with rfl | hj
        · exact absurd rfl hji
        · show (upd s1.clients i _ j).seen = _
          rw [upd_ne _ hji]; exact hseen1 j hj

/-- **A caught-up state can always be reached.** After any schedule `evs₀` in which the listed
ids are their clients' alone, there is a continuation with no injection (first conjunct) and no
new user action (second conjunct: nobody's record of actions grows), namely deliver the
outstanding ops and then one reply each, after which every listed client has nothing pending,
has received the whole log, finds everything its user ever did in the log, and shows the replay
of the log; so all of them show the same state.

This is possibility, not a promise of delivery: it exhibits a schedule, and says nothing about
what a network does. -/
theorem Sys.can_converge (M : Machine σ μ) (evs₀ : List (Ev μ)) (ids : List Nat)
    (hown : ∀ i ∈ ids, OwnId i evs₀) :
    ∃ evs : List (Ev μ),
      (∀ j, OwnId j evs) ∧
      (Sys.run M (Sys.init M) (evs₀ ++ evs)).sent = (Sys.run M (Sys.init M) evs₀).sent ∧
      ∀ i ∈ ids,
        ((Sys.run M (Sys.init M) (evs₀ ++ evs)).clients i).pending = [] ∧
        ((Sys.run M (Sys.init M) (evs₀ ++ evs)).clients i).seen = (Sys.run M (Sys.init M) (evs₀ ++ evs)).server.log.length ∧
        msgs (ownEntries i (Sys.run M (Sys.init M) (evs₀ ++ evs)).server.log) = (Sys.run M (Sys.init M) evs₀).sent i ∧
        ((Sys.run M (Sys.init M) (evs₀ ++ evs)).clients i).view M =
          M.run M.init (Sys.run M (Sys.init M) (evs₀ ++ evs)).server.log := by
  have h0 := Sys.inv_run M evs₀
  have ho0 : ∀ i ∈ ids, (Sys.run M (Sys.init M) evs₀).Own M i := fun i hi => Sys.own_run M evs₀ i (hown i hi)
  generalize hs0 : Sys.run M (Sys.init M) evs₀ = s0 at h0 ho0
  obtain ⟨evs1, hown1, hs1, _, hfull1⟩ := Sys.flush_all M ids s0 h0 ho0
  have hinv1 := Sys.inv_run' M evs1 s0 h0
  obtain ⟨evs2, hown2, hs2, hsv2, hseen2⟩ := Sys.reply_all M ids (Sys.run M s0 evs1) hinv1
  refine ⟨evs1 ++ evs2, fun j => (hown1 j).append (hown2 j), ?_, ?_⟩
  all_goals rw [Sys.run_append, hs0, Sys.run_append]
  · rw [hs2, hs1]
  · intro i hi
    have hinv2 := Sys.inv_run' M evs2 _ hinv1
    have hoi2 := Sys.own_run' M evs2 _ hinv1 i (Sys.own_run' M evs1 s0 h0 i (ho0 i hi) (hown1 i)) (hown2 i)
    generalize Sys.run M (Sys.run M s0 evs1) evs2 = s2 at hinv2 hoi2 hs2 hsv2 hseen2
    have hseen : (s2.clients i).seen = s2.server.log.length := by rw [hseen2 i hi, hsv2]
    have hcount : countOwn i s2.server.log = (s0.sent i).length := by rw [hsv2, hfull1 i hi]
    have hsent : s2.sent i = s0.sent i := by rw [hs2, hs1]
    have hc := hoi2.client
    have hacked : (s2.clients i).acked = (s0.sent i).length := by
      rw [hc.acked, hinv2.id i, hseen, List.take_length, hcount]
    have hpend : (s2.clients i).pending = [] := by
      rw [hc.pending, hsent, hacked, List.drop_length]
    refine ⟨hpend, hseen, ?_, hinv2.caught_up i hseen hpend⟩
    have := hoi2.ownMsgs
    rw [hcount, hsent, List.take_length] at this
    exact this

/-! ## Typed messages over a log of strings -/

/-- A log of strings as the typed machine reads it: the entries that decode, each with its
sender, in order. -/
def Codec.decodeAll (C : Codec μ) (es : List (Nat × String)) : List (Nat × μ) :=
  es.filterMap fun e => (C.dec e.2).map fun m => (e.1, m)

/-- Running the wire machine over strings is running the typed machine over what decodes. -/
theorem wire_run (M : Machine σ μ) (C : Codec μ) (s : σ) (es : List (Nat × String)) :
    (M.wire C).run s es = M.run s (C.decodeAll es) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [Machine.run_cons, ih]
    cases h : C.dec e.2 <;> simp [Machine.wire, h, Codec.decodeAll]

/-- **Whatever is in the log.** A property of the typed machine proved for every list of (sender,
message) entries holds for the wire machine over every list of (sender, string) entries: strings
that do not decode, and strings no honest tab would send, included. -/
theorem wire_inv (M : Machine σ μ) (C : Codec μ) (P : σ → Prop) (hP : ∀ es, P (M.run M.init es))
    (es : List (Nat × String)) : P ((M.wire C).run (M.wire C).init es) := by
  rw [wire_run]; exact hP _

/-- **Every screen, over a log of strings.** In a system whose log holds strings and whose tabs
run the wire machine, a property of the typed machine proved for every list of (sender, message)
entries holds on every client's screen after every schedule, whatever strings were logged and
whoever logged them. -/
theorem Sys.wire_screen_inv (M : Machine σ μ) (C : Codec μ) (P : σ → Prop) (hP : ∀ es, P (M.run M.init es))
    (evs : List (Ev String)) (i : Nat) :
    P (((Sys.run (M.wire C) (Sys.init (M.wire C)) evs).clients i).view (M.wire C)) :=
  Sys.screen_inv (M.wire C) P (wire_inv M C P hP) evs i

/-! ## Axiom audit (checked on every build) -/

/-- info: 'LeanUI.Sync.Sys.inv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.inv_run
/-- info: 'LeanUI.Sync.Sys.screen_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.screen_eq_run
/-- info: 'LeanUI.Sync.Sys.screen_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.screen_inv
/-- info: 'LeanUI.Sync.Sys.log_once_in_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.log_once_in_order
/-- info: 'LeanUI.Sync.Sys.nothing_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.nothing_lost
/-- info: 'LeanUI.Sync.Sys.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.agree
/-- info: 'LeanUI.Sync.Sys.can_converge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.can_converge
/-- info: 'LeanUI.Sync.Sys.own_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.own_run
/-- info: 'LeanUI.Sync.Sys.Own.outbox_genuine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Sys.Own.outbox_genuine
/-- info: 'LeanUI.Sync.Server.submit_ownEntries_of_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms Server.submit_ownEntries_of_ne
/-- info: 'LeanUI.Sync.wire_run' depends on axioms: [propext] -/
#guard_msgs in #print axioms wire_run
/-- info: 'LeanUI.Sync.wire_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms wire_inv
/-- info: 'LeanUI.Sync.Sys.wire_screen_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.wire_screen_inv
/-- info: 'LeanUI.Sync.stale_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms stale_slice
/-- info: 'LeanUI.Sync.Sys.step_stale_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.step_stale_reply
/-- info: 'LeanUI.Sync.Machine.run_inv' does not depend on any axioms -/
#guard_msgs in #print axioms Machine.run_inv

end LeanUI.Sync
