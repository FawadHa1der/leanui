module
public import LeanUI.Sync
/-!
# Shared state by replay, machine-checked

Theorems about the definitions of `LeanUI.Sync`, for every `Machine` (every app) and every
schedule. Everything here is proved with no `sorry` and only the standard axioms; the
`#guard_msgs` blocks at the end make `lake build` fail if that ever changes.

**The model.** `Sys` is a sequencer (`Server`), clients indexed by id, and a ghost record `sent`
of what each user did. A schedule is any list of events (`Ev`):

* `act i m`: user `i` does `m`; it shows on `i`'s screen at once;
* `deliver i k`: the network hands the sequencer the `k`-th op client `i` produced: any op, any
  number of times, in any order. Never delivering it is a schedule too;
* `reply i start n`: client `i` receives entries `start, …, start + n - 1` of the log: any slice,
  at any time. A reply computed from an earlier, shorter log is such a slice (`stale_slice`), so
  stale, overlapping, repeated and reordered replies are schedules.

**Proved, for every schedule that starts from `Sys.init`:**

* `Sys.inv_run`: the invariant `Sys.Inv` holds.
* `Sys.screen_eq_run`: what client `i` shows is the machine run from `init` over the log prefix
  it has received followed by its own unconfirmed messages, each with sender `i`.
* `Sys.screen_inv`: so a property proved for every list of (sender, message) entries holds on
  every screen: optimistic, stale or caught up.
* `Sys.log_exactly_once`: the entries the log holds under id `i` are the first messages user `i`
  did, in the order they were done, each once, numbered 0, 1, 2, …
* `Sys.nothing_lost`: nothing user `i` did is lost or doubled on `i`'s own screen: `i`'s messages
  in the log prefix it has received, followed by its pending messages, are exactly what `i` did,
  in order. This is about the screen and the log: it does not say that a pending message is ever
  delivered, nor that a message had the effect its user meant.
* `Sys.agree`: two clients that have received the whole log and have nothing pending show the
  same state: the replay of the log.
* `Sys.can_converge`: from every reachable state, a state in which every listed client is caught
  up with nothing pending can be reached with no new user action (deliver the outstanding ops,
  then one reply each). This is possibility, not a promise of delivery: the theorem exhibits a
  schedule, and nothing here says that a network follows it.
* `wire_run`, `wire_inv`, `Sys.wire_screen_inv`: the same over a log of strings. Strings that do
  not decode are skipped, so a property of the typed machine proved for every list of entries
  holds for the machine tabs run (`Machine.wire`) over every list of (sender, string) entries,
  malformed ones included, and so on every screen of a system whose log holds strings.

`Server.submit_ownOps_of_ne`: an op submitted under one id, whatever it carries, leaves every
other id's entries as they were. That is the sequencer's part of "a tab cannot act as another
tab". The other part, that the id an op is submitted under is the tab that sent it, is a check a
server makes before it submits, and is outside these proofs.

**Assumed by the model, not proved.** These are about the system around the proved functions:

* every op handed to the sequencer under id `i` is one that client `i` produced (`Ev.deliver` can
  express nothing else). In a deployment this needs ids that are never shared and a check of who
  is sending; that check is outside these proofs;
* there is one log, it only grows and is never lost, and every reply is a slice of it;
* a client's state changes only through `Client.act` and `Client.receive`;
* every tab and the model run the same `step`, and it computes the same function everywhere.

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

/-! ## Logs -/

/-- The messages of a log, without their senders. -/
def msgs (l : List (Op μ)) : List μ := l.map (·.msg)

theorem entries_append (a b : List (Op μ)) : entries (a ++ b) = entries a ++ entries b := by
  simp [entries]

theorem ownOps_append (i : Nat) (a b : List (Op μ)) : ownOps i (a ++ b) = ownOps i a ++ ownOps i b := by
  simp [ownOps, List.filter_append]

theorem countOwn_append (i : Nat) (a b : List (Op μ)) : countOwn i (a ++ b) = countOwn i a + countOwn i b := by
  simp [countOwn, ownOps_append]

theorem ownOps_singleton_self (i k : Nat) (m : μ) : ownOps i [(⟨i, k, m⟩ : Op μ)] = [⟨i, k, m⟩] := by
  simp [ownOps]

theorem ownOps_singleton_of_ne {i : Nat} {op : Op μ} (h : op.client ≠ i) : ownOps i [op] = [] := by
  simp [ownOps, h]

theorem countOwn_take_le (i : Nat) (l : List (Op μ)) (n : Nat) : countOwn i (l.take n) ≤ countOwn i l := by
  have := countOwn_append i (l.take n) (l.drop n)
  rw [List.take_append_drop] at this
  omega

theorem ownOps_take_prefix (i : Nat) (l : List (Op μ)) (n : Nat) :
    ownOps i (l.take n) = (ownOps i l).take (countOwn i (l.take n)) := by
  have h : ownOps i (l.take n) <+: ownOps i l := (List.take_prefix n l).filter _
  exact List.prefix_iff_eq_take.1 h

/-! ## The sequencer -/

/-- **An op touches only its own sender's entries.** An op submitted under one id, whatever its
sequence number and message, leaves every other id's entries as they were. -/
theorem Server.submit_ownOps_of_ne (sv : Server μ) (op : Op μ) (i : Nat) (h : op.client ≠ i) :
    ownOps i (sv.submit op).log = ownOps i sv.log := by
  unfold Server.submit
  split
  · show ownOps i (sv.log ++ [op]) = _
    rw [ownOps_append, ownOps_singleton_of_ne h, List.append_nil]
  · rfl

/-- The log only grows: a submission appends its op or changes nothing. -/
theorem Server.submit_log (sv : Server μ) (op : Op μ) :
    (sv.submit op).log = sv.log ∨ (sv.submit op).log = sv.log ++ [op] := by
  unfold Server.submit
  split
  · exact .inr rfl
  · exact .inl rfl

/-! ## One client against a log -/

/-- What ties a client to a log. `sent` is a ghost: everything this client's user ever did, in
order. -/
structure Client.Inv (M : Machine σ μ) (log : List (Op μ)) (sent : List μ) (c : Client σ μ) : Prop where
  seen_le : c.seen ≤ log.length
  confirmed : c.confirmed = M.run M.init (entries (log.take c.seen))
  acked : c.acked = countOwn c.id (log.take c.seen)
  pending : c.pending = sent.drop c.acked

/-- **Receive is safe for every slice.** Whatever slice of the log a reply carries and whatever
the client already has, the client keeps the invariant, never moves backwards and keeps its id. -/
theorem Client.inv_receive (M : Machine σ μ) (log : List (Op μ)) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M log sent) (start n : Nat) :
    (c.receive M start ((log.drop start).take n)).Inv M log sent ∧
      c.seen ≤ (c.receive M start ((log.drop start).take n)).seen ∧
      (c.receive M start ((log.drop start).take n)).id = c.id := by
  unfold Client.receive
  split
  · next hle =>
    have hfresh : ((log.drop start).take n).drop (c.seen - start)
        = (log.drop c.seen).take (n - (c.seen - start)) := by
      rw [List.drop_take, List.drop_drop]
      congr 2; omega
    simp only [hfresh]
    generalize n - (c.seen - start) = k
    have hlen : ((log.drop c.seen).take k).length = min k (log.length - c.seen) := by simp
    have htake : log.take (c.seen + ((log.drop c.seen).take k).length) = log.take c.seen ++ (log.drop c.seen).take k := by
      rw [List.take_add]; congr 1
      rw [hlen]; simp
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, trivial⟩
    · have := h.seen_le; simp only [hlen]; omega
    · simp only [htake, entries_append, Machine.run_append]
      rw [h.confirmed]
    · simp only [htake, countOwn_append, h.acked]
    · simp only [h.pending, List.drop_drop]
    · simp
  · exact ⟨h, Nat.le_refl _, rfl⟩

theorem Client.inv_act (M : Machine σ μ) (log : List (Op μ)) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M log sent) (hs : c.acked ≤ sent.length) (m : μ) :
    (c.act m).Inv M log (sent ++ [m]) := by
  refine ⟨h.seen_le, h.confirmed, h.acked, ?_⟩
  show c.pending ++ [m] = (sent ++ [m]).drop c.acked
  rw [List.drop_append_of_le_length hs, h.pending]

/-- The log may grow behind a client's back. -/
theorem Client.inv_log_append (M : Machine σ μ) (log extra : List (Op μ)) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M log sent) : c.Inv M (log ++ extra) sent := by
  have hle := h.seen_le
  refine ⟨by simp; omega, ?_, ?_, h.pending⟩
  · rw [List.take_append_of_le_length hle]; exact h.confirmed
  · rw [List.take_append_of_le_length hle]; exact h.acked

theorem Client.view_eq_run (M : Machine σ μ) (log : List (Op μ)) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M log sent) :
    c.view M = M.run M.init (entries (log.take c.seen) ++ c.pending.map fun m => (c.id, m)) := by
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
  /-- Ghost: everything user `i` ever did, in order. No function of the system reads it. -/
  sent : Nat → List μ := fun _ => []

/-- An empty log; nobody has received or done anything. -/
def Sys.init (M : Machine σ μ) : Sys σ μ := { clients := fun i => Client.new M i }

/-- What can happen. A schedule is any list of these. -/
inductive Ev (μ : Type) where
  /-- User `i` does `m`: it shows on `i`'s screen at once. -/
  | act (i : Nat) (m : μ)
  /-- The network hands the sequencer the `k`-th op client `i` produced (if there is one): any
  op, any number of times, in any order. Never delivering it is a schedule too. -/
  | deliver (i k : Nat)
  /-- Client `i` receives entries `start, …, start + n - 1` of the log. A reply computed from an
  earlier log is such a slice of the current one (`stale_slice`). -/
  | reply (i start n : Nat)

def Sys.step (M : Machine σ μ) (s : Sys σ μ) : Ev μ → Sys σ μ
  | .act i m => { s with clients := upd s.clients i ((s.clients i).act m), sent := upd s.sent i (s.sent i ++ [m]) }
  | .deliver i k =>
    match (s.sent i)[k]? with
    | some m => { s with server := s.server.submit ⟨i, k, m⟩ }
    | none => s
  | .reply i start n => { s with clients := upd s.clients i ((s.clients i).receive M start (s.server.slice start n)) }

def Sys.run (M : Machine σ μ) (s : Sys σ μ) (evs : List (Ev μ)) : Sys σ μ := evs.foldl (Sys.step M) s

theorem Sys.run_cons (M : Machine σ μ) (s : Sys σ μ) (e : Ev μ) (evs : List (Ev μ)) :
    Sys.run M s (e :: evs) = Sys.run M (s.step M e) evs := rfl

theorem Sys.run_append (M : Machine σ μ) (s : Sys σ μ) (as bs : List (Ev μ)) :
    Sys.run M s (as ++ bs) = Sys.run M (Sys.run M s as) bs := by simp [Sys.run, List.foldl_append]

/-- A reply computed from an earlier, shorter log is a slice of the current log. -/
theorem stale_slice (log : List (Op μ)) (len start n : Nat) :
    ((log.take len).drop start).take n = (log.drop start).take (min n (len - start)) := by
  rw [List.drop_take, List.take_take]

/-- So a reply that was computed when the log had only `len` entries, and arrives now, is an
`Ev.reply` (with a smaller `n`): late replies are schedules too. -/
theorem Sys.step_stale_reply (M : Machine σ μ) (s : Sys σ μ) (i start n len : Nat) :
    ({ s with clients := (upd s.clients i ((s.clients i).receive M start (((s.server.log.take len).drop start).take n))) } : Sys σ μ) =
      s.step M (.reply i start (min n (len - start))) := by
  simp only [Sys.step, Server.slice, stale_slice]

/-- What every schedule keeps true. -/
structure Sys.Inv (M : Machine σ μ) (s : Sys σ μ) : Prop where
  /-- Client `i`'s entries in the log are its first messages, in the order it sent them. -/
  ownMsgs : ∀ i, msgs (ownOps i s.server.log) = (s.sent i).take (countOwn i s.server.log)
  /-- … numbered `0, 1, 2, …` without gap or repetition. -/
  ownSeqs : ∀ i, (ownOps i s.server.log).map (·.seq) = List.range (countOwn i s.server.log)
  le : ∀ i, countOwn i s.server.log ≤ (s.sent i).length
  client : ∀ i, (s.clients i).Inv M s.server.log (s.sent i)
  id : ∀ i, (s.clients i).id = i

theorem Sys.inv_init (M : Machine σ μ) : (Sys.init M).Inv M :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => Nat.zero_le _, fun _ => ⟨Nat.zero_le _, rfl, rfl, rfl⟩, fun _ => rfl⟩

theorem Sys.inv_step (M : Machine σ μ) (s : Sys σ μ) (h : s.Inv M) (e : Ev μ) : (s.step M e).Inv M := by
  cases e with
  | act i m =>
    refine ⟨fun j => ?_, h.ownSeqs, fun j => ?_, fun j => ?_, fun j => ?_⟩
    · show msgs (ownOps j s.server.log) = (upd s.sent i (s.sent i ++ [m]) j).take (countOwn j s.server.log)
      by_cases hj : j = i
      · subst hj; rw [upd_same, List.take_append_of_le_length (h.le j)]; exact h.ownMsgs j
      · rw [upd_ne _ hj]; exact h.ownMsgs j
    · show countOwn j s.server.log ≤ (upd s.sent i (s.sent i ++ [m]) j).length
      by_cases hj : j = i
      · subst hj; rw [upd_same]; have := h.le j; simp; omega
      · rw [upd_ne _ hj]; exact h.le j
    · show (upd s.clients i ((s.clients i).act m) j).Inv M s.server.log (upd s.sent i (s.sent i ++ [m]) j)
      by_cases hj : j = i
      · subst hj; rw [upd_same, upd_same]
        refine Client.inv_act M _ _ _ (h.client j) ?_ m
        rw [(h.client j).acked, h.id j]
        exact Nat.le_trans (countOwn_take_le _ _ _) (h.le j)
      · rw [upd_ne _ hj, upd_ne _ hj]; exact h.client j
    · show (upd s.clients i ((s.clients i).act m) j).id = j
      by_cases hj : j = i
      · subst hj; rw [upd_same]; exact h.id j
      · rw [upd_ne _ hj]; exact h.id j
  | deliver i k =>
    simp only [Sys.step]
    split
    · next m hm =>
      simp only [Server.submit]
      split
      · next hk =>
        have hk' : k = countOwn i s.server.log := hk
        have hlt : k < (s.sent i).length := (List.getElem?_eq_some_iff.1 hm).1
        refine ⟨fun j => ?_, fun j => ?_, fun j => ?_, fun j => ?_, h.id⟩
        · show msgs (ownOps j (s.server.log ++ [⟨i, k, m⟩])) = (s.sent j).take (countOwn j (s.server.log ++ [⟨i, k, m⟩]))
          rw [countOwn_append, ownOps_append]
          by_cases hj : j = i
          · subst hj
            have h1 : ownOps j [(⟨j, k, m⟩ : Op μ)] = [⟨j, k, m⟩] := ownOps_singleton_self j k m
            have h2 : countOwn j [(⟨j, k, m⟩ : Op μ)] = 1 := by simp [countOwn, h1]
            rw [h1, h2, ← hk', List.take_add_one, hm]
            simp only [msgs, List.map_append, List.map_cons, List.map_nil, Option.toList_some]
            have := h.ownMsgs j
            rw [← hk'] at this
            simp only [msgs] at this
            rw [this]
          · have h1 : ownOps j [(⟨i, k, m⟩ : Op μ)] = [] := ownOps_singleton_of_ne fun e => hj e.symm
            have h2 : countOwn j [(⟨i, k, m⟩ : Op μ)] = 0 := by simp [countOwn, h1]
            rw [h1, h2, List.append_nil, Nat.add_zero]; exact h.ownMsgs j
        · show (ownOps j (s.server.log ++ [⟨i, k, m⟩])).map (·.seq) = List.range (countOwn j (s.server.log ++ [⟨i, k, m⟩]))
          rw [countOwn_append, ownOps_append]
          by_cases hj : j = i
          · subst hj
            have h1 : ownOps j [(⟨j, k, m⟩ : Op μ)] = [⟨j, k, m⟩] := ownOps_singleton_self j k m
            have h2 : countOwn j [(⟨j, k, m⟩ : Op μ)] = 1 := by simp [countOwn, h1]
            rw [h1, h2, List.range_succ, List.map_append, h.ownSeqs j, ← hk']
            rfl
          · have h1 : ownOps j [(⟨i, k, m⟩ : Op μ)] = [] := ownOps_singleton_of_ne fun e => hj e.symm
            have h2 : countOwn j [(⟨i, k, m⟩ : Op μ)] = 0 := by simp [countOwn, h1]
            rw [h1, h2, List.append_nil, Nat.add_zero]; exact h.ownSeqs j
        · show countOwn j (s.server.log ++ [⟨i, k, m⟩]) ≤ (s.sent j).length
          rw [countOwn_append]
          by_cases hj : j = i
          · subst hj
            have h2 : countOwn j [(⟨j, k, m⟩ : Op μ)] = 1 := by simp [countOwn, ownOps]
            rw [h2, ← hk']; omega
          · have hne : ¬ i = j := fun e => hj e.symm
            have h2 : countOwn j [(⟨i, k, m⟩ : Op μ)] = 0 := by simp [countOwn, ownOps, hne]
            rw [h2]; exact h.le j
        · exact Client.inv_log_append M _ _ _ _ (h.client j)
      · exact h
    · exact h
  | reply i start n =>
    have hr := Client.inv_receive M s.server.log (s.sent i) (s.clients i) (h.client i) start n
    refine ⟨h.ownMsgs, h.ownSeqs, h.le, fun j => ?_, fun j => ?_⟩
    · show (upd s.clients i ((s.clients i).receive M start (s.server.slice start n)) j).Inv M s.server.log (s.sent j)
      by_cases hj : j = i
      · subst hj; rw [upd_same]; exact hr.1
      · rw [upd_ne _ hj]; exact h.client j
    · show (upd s.clients i ((s.clients i).receive M start (s.server.slice start n)) j).id = j
      by_cases hj : j = i
      · subst hj; rw [upd_same]; exact hr.2.2.trans (h.id j)
      · rw [upd_ne _ hj]; exact h.id j

theorem Sys.inv_run' (M : Machine σ μ) (evs : List (Ev μ)) (s : Sys σ μ) (h : s.Inv M) : (Sys.run M s evs).Inv M := by
  induction evs generalizing s with
  | nil => exact h
  | cons e rest ih => exact ih _ (Sys.inv_step M s h e)

/-- **The invariant holds after every schedule.** -/
theorem Sys.inv_run (M : Machine σ μ) (evs : List (Ev μ)) : (Sys.run M (Sys.init M) evs).Inv M :=
  Sys.inv_run' M evs _ (Sys.inv_init M)

/-! ## What follows, for every schedule -/

/-- **Every screen is a replay.** After any schedule, what client `i` shows is the machine run
from `init` over the log prefix it has received followed by its own unconfirmed messages, each
with sender `i`. -/
theorem Sys.screen_eq_run (M : Machine σ μ) (evs : List (Ev μ)) (i : Nat) :
    let s := Sys.run M (Sys.init M) evs
    (s.clients i).view M =
      M.run M.init (entries (s.server.log.take (s.clients i).seen) ++ (s.clients i).pending.map fun m => (i, m)) := by
  intro s
  have h := Sys.inv_run M evs
  have := Client.view_eq_run M _ _ _ (h.client i)
  rw [h.id i] at this
  exact this

/-- **App rules lift to every screen.** A property of the machine proved for every list of
(sender, message) entries holds on every client's screen after every schedule: optimistic, stale
or caught up. -/
theorem Sys.screen_inv (M : Machine σ μ) (P : σ → Prop) (hP : ∀ es, P (M.run M.init es))
    (evs : List (Ev μ)) (i : Nat) : P (((Sys.run M (Sys.init M) evs).clients i).view M) := by
  have := Sys.screen_eq_run M evs i
  simp only at this
  rw [this]; exact hP _

/-- **The log holds each client's messages once and in order.** After any schedule, the entries
under id `i` carry the first messages user `i` did, in the order they were done, and are numbered
`0, 1, 2, …`: none twice, none out of order, none that `i` did not send. -/
theorem Sys.log_exactly_once (M : Machine σ μ) (evs : List (Ev μ)) (i : Nat) :
    let s := Sys.run M (Sys.init M) evs
    msgs (ownOps i s.server.log) = (s.sent i).take (countOwn i s.server.log) ∧
    (ownOps i s.server.log).map (·.seq) = List.range (countOwn i s.server.log) :=
  ⟨(Sys.inv_run M evs).ownMsgs i, (Sys.inv_run M evs).ownSeqs i⟩

theorem Sys.Inv.nothing_lost {M : Machine σ μ} {s : Sys σ μ} (h : s.Inv M) (i : Nat) :
    msgs (ownOps i (s.server.log.take (s.clients i).seen)) ++ (s.clients i).pending = s.sent i := by
  have hc := h.client i
  have hid := h.id i
  have hacked : (s.clients i).acked = countOwn i (s.server.log.take (s.clients i).seen) := by
    rw [hc.acked, hid]
  rw [ownOps_take_prefix, ← hacked, hc.pending]
  have h1 : msgs ((ownOps i s.server.log).take (s.clients i).acked) = (msgs (ownOps i s.server.log)).take (s.clients i).acked := by
    simp [msgs, List.map_take]
  have hle : (s.clients i).acked ≤ countOwn i s.server.log := by
    rw [hacked]; exact countOwn_take_le _ _ _
  rw [h1, h.ownMsgs i, List.take_take, Nat.min_eq_left hle, List.take_append_drop]

/-- **Nothing a user did is lost or doubled on their own screen.** After any schedule, user `i`'s
messages in the log prefix `i` has received, followed by `i`'s pending messages, are exactly what
`i` did, in order. (Whether a pending message ever reaches the log is not part of this.) -/
theorem Sys.nothing_lost (M : Machine σ μ) (evs : List (Ev μ)) (i : Nat) :
    let s := Sys.run M (Sys.init M) evs
    msgs (ownOps i (s.server.log.take (s.clients i).seen)) ++ (s.clients i).pending = s.sent i :=
  (Sys.inv_run M evs).nothing_lost i

theorem Sys.Inv.caught_up {M : Machine σ μ} {s : Sys σ μ} (h : s.Inv M) (i : Nat)
    (hseen : (s.clients i).seen = s.server.log.length) (hpend : (s.clients i).pending = []) :
    (s.clients i).view M = M.run M.init (entries s.server.log) := by
  simp [Client.view, hpend, (h.client i).confirmed, hseen]

/-- **Agreement, when caught up with nothing pending.** After any schedule, two clients that have
received the whole log and have nothing pending show the same state: the replay of the log. -/
theorem Sys.agree (M : Machine σ μ) (evs : List (Ev μ)) (i j : Nat) :
    let s := Sys.run M (Sys.init M) evs
    (s.clients i).seen = s.server.log.length → (s.clients i).pending = [] →
    (s.clients j).seen = s.server.log.length → (s.clients j).pending = [] →
    (s.clients i).view M = (s.clients j).view M ∧ (s.clients i).view M = M.run M.init (entries s.server.log) := by
  intro s hi pi hj pj
  have h := Sys.inv_run M evs
  exact ⟨(h.caught_up i hi pi).trans (h.caught_up j hj pj).symm, h.caught_up i hi pi⟩

/-- Everything a client has to send (`Client.outbox`), so every op it ever sends, is an op
`Ev.deliver` covers: under its own id, with at sequence number `k` the `k`-th message its user
did. -/
theorem Sys.Inv.outbox_genuine {M : Machine σ μ} {s : Sys σ μ} (h : s.Inv M) (i : Nat) :
    ∀ op ∈ (s.clients i).outbox, op.client = i ∧ (s.sent i)[op.seq]? = some op.msg := by
  intro op hop
  simp only [Client.outbox, List.mem_map] at hop
  obtain ⟨⟨m, k⟩, hmem, rfl⟩ := hop
  rw [List.mem_zipIdx_iff_getElem?] at hmem
  simp only at hmem
  refine ⟨h.id i, ?_⟩
  rw [(h.client i).pending, List.getElem?_drop] at hmem
  exact hmem

/-! ## A caught-up state can always be reached -/

/-- Delivering the next op the sequencer is waiting for from client `i` appends it. -/
theorem Sys.step_deliver_next (M : Machine σ μ) (s : Sys σ μ) (i : Nat) (m : μ)
    (hm : (s.sent i)[countOwn i s.server.log]? = some m) :
    s.step M (.deliver i (countOwn i s.server.log)) =
      { s with server := { log := s.server.log ++ [⟨i, countOwn i s.server.log, m⟩] } } := by
  simp [Sys.step, hm, Server.submit]

/-- Client `i`'s outstanding ops can all be delivered: afterwards the log holds everything `i`
did; nobody's screen and nobody's record of actions changed, and no other client lost an entry. -/
theorem Sys.flush_one (M : Machine σ μ) (i : Nat) :
    ∀ (d : Nat) (s : Sys σ μ), s.Inv M → (s.sent i).length - countOwn i s.server.log = d →
    ∃ evs : List (Ev μ), (Sys.run M s evs).Inv M ∧ (Sys.run M s evs).sent = s.sent ∧
      (Sys.run M s evs).clients = s.clients ∧
      countOwn i (Sys.run M s evs).server.log = (s.sent i).length ∧
      ∀ j, countOwn j s.server.log ≤ countOwn j (Sys.run M s evs).server.log := by
  intro d
  induction d with
  | zero =>
    intro s h hd
    refine ⟨[], h, rfl, rfl, ?_, fun _ => Nat.le_refl _⟩
    have := h.le i
    show countOwn i s.server.log = (s.sent i).length
    omega
  | succ d ih =>
    intro s h hd
    have hlt : countOwn i s.server.log < (s.sent i).length := by omega
    have hm : (s.sent i)[countOwn i s.server.log]? = some ((s.sent i)[countOwn i s.server.log]) :=
      List.getElem?_eq_getElem hlt
    have hstep := Sys.step_deliver_next M s i _ hm
    have h1 : (s.step M (.deliver i (countOwn i s.server.log))).Inv M := Sys.inv_step M s h _
    generalize hs1 : s.step M (.deliver i (countOwn i s.server.log)) = s1 at hstep h1
    have hsent : s1.sent = s.sent := by rw [hstep]
    have hclients : s1.clients = s.clients := by rw [hstep]
    have hcount : ∀ j, countOwn j s.server.log ≤ countOwn j s1.server.log := by
      intro j; rw [hstep]; show _ ≤ countOwn j (s.server.log ++ _); rw [countOwn_append]; omega
    have hcounti : countOwn i s1.server.log = countOwn i s.server.log + 1 := by
      rw [hstep]; show countOwn i (s.server.log ++ _) = _; rw [countOwn_append]; simp [countOwn, ownOps]
    obtain ⟨evs, hinv, hs, hc, hfull, hmono⟩ := ih s1 h1 (by rw [hsent, hcounti]; omega)
    refine ⟨.deliver i (countOwn i s.server.log) :: evs, ?_, ?_, ?_, ?_, ?_⟩
    all_goals rw [Sys.run_cons, hs1]
    · exact hinv
    · rw [hs, hsent]
    · rw [hc, hclients]
    · rw [hfull, hsent]
    · intro j; exact Nat.le_trans (hcount j) (hmono j)

/-- The outstanding ops of every listed client can be delivered. -/
theorem Sys.flush_all (M : Machine σ μ) (ids : List Nat) (s : Sys σ μ) (h : s.Inv M) :
    ∃ evs : List (Ev μ), (Sys.run M s evs).Inv M ∧ (Sys.run M s evs).sent = s.sent ∧
      (Sys.run M s evs).clients = s.clients ∧
      ∀ i ∈ ids, countOwn i (Sys.run M s evs).server.log = (s.sent i).length := by
  induction ids with
  | nil => exact ⟨[], h, rfl, rfl, fun _ hi => by simp at hi⟩
  | cons i rest ih =>
    obtain ⟨evs1, hinv1, hs1, hc1, hfull1⟩ := ih
    obtain ⟨evs2, hinv2, hs2, hc2, hfull2, hmono2⟩ := Sys.flush_one M i _ (Sys.run M s evs1) hinv1 rfl
    refine ⟨evs1 ++ evs2, ?_, ?_, ?_, ?_⟩
    all_goals rw [Sys.run_append]
    · exact hinv2
    · rw [hs2, hs1]
    · rw [hc2, hc1]
    · intro j hj
      simp only [List.mem_cons] at hj
      rcases hj with rfl | hj
      · rw [hfull2, hs1]
      · have hle := hinv2.le j
        have hge := hmono2 j
        rw [hfull1 j hj] at hge
        rw [hs2, hs1] at hle
        omega

/-- One reply with the whole log brings a client up to date. -/
theorem Sys.reply_seen (M : Machine σ μ) (s : Sys σ μ) (h : s.Inv M) (i : Nat) :
    ((s.step M (.reply i 0 s.server.log.length)).clients i).seen = s.server.log.length := by
  have hle := (h.client i).seen_le
  simp only [Sys.step, upd_same, Client.receive, Server.slice, Nat.zero_le, ite_true, List.drop_zero, Nat.sub_zero]
  simp only [List.take_length, List.length_drop]
  omega

/-- Every listed client can receive the whole log: afterwards each has all of it; the log and the
record of actions did not change. -/
theorem Sys.reply_all (M : Machine σ μ) (ids : List Nat) (s : Sys σ μ) (h : s.Inv M) :
    ∃ evs : List (Ev μ), (Sys.run M s evs).Inv M ∧ (Sys.run M s evs).sent = s.sent ∧
      (Sys.run M s evs).server = s.server ∧
      ∀ i ∈ ids, ((Sys.run M s evs).clients i).seen = s.server.log.length := by
  induction ids with
  | nil => exact ⟨[], h, rfl, rfl, fun _ hi => by simp at hi⟩
  | cons i rest ih =>
    obtain ⟨evs1, hinv1, hs1, hsv1, hseen1⟩ := ih
    generalize hrun : Sys.run M s evs1 = s1 at hinv1 hs1 hsv1 hseen1
    have hstep : Sys.run M s (evs1 ++ [.reply i 0 s.server.log.length]) = s1.step M (.reply i 0 s.server.log.length) := by
      rw [Sys.run_append, hrun]; rfl
    refine ⟨evs1 ++ [.reply i 0 s.server.log.length], ?_, ?_, ?_, ?_⟩
    all_goals rw [hstep]
    · exact Sys.inv_step M s1 hinv1 _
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

/-- **A caught-up state can always be reached.** After any schedule `evs₀` there is a
continuation with no new user action (deliver the outstanding ops, then one reply each) after
which every listed client has nothing pending, has received the whole log, finds everything its
user ever did in the log, and shows the replay of the log; so all of them show the same state.

This is possibility, not a promise of delivery: it exhibits a schedule, and says nothing about
what a network does. -/
theorem Sys.can_converge (M : Machine σ μ) (evs₀ : List (Ev μ)) (ids : List Nat) :
    ∃ evs : List (Ev μ),
      (Sys.run M (Sys.init M) (evs₀ ++ evs)).sent = (Sys.run M (Sys.init M) evs₀).sent ∧
      ∀ i ∈ ids,
        ((Sys.run M (Sys.init M) (evs₀ ++ evs)).clients i).pending = [] ∧
        ((Sys.run M (Sys.init M) (evs₀ ++ evs)).clients i).seen = (Sys.run M (Sys.init M) (evs₀ ++ evs)).server.log.length ∧
        msgs (ownOps i (Sys.run M (Sys.init M) (evs₀ ++ evs)).server.log) = (Sys.run M (Sys.init M) evs₀).sent i ∧
        ((Sys.run M (Sys.init M) (evs₀ ++ evs)).clients i).view M =
          M.run M.init (entries (Sys.run M (Sys.init M) (evs₀ ++ evs)).server.log) := by
  have h0 := Sys.inv_run M evs₀
  generalize hs0 : Sys.run M (Sys.init M) evs₀ = s0 at h0
  obtain ⟨evs1, hinv1, hs1, _, hfull1⟩ := Sys.flush_all M ids s0 h0
  obtain ⟨evs2, hinv2, hs2, hsv2, hseen2⟩ := Sys.reply_all M ids (Sys.run M s0 evs1) hinv1
  refine ⟨evs1 ++ evs2, ?_, ?_⟩
  all_goals rw [Sys.run_append, hs0, Sys.run_append]
  · rw [hs2, hs1]
  · intro i hi
    generalize Sys.run M (Sys.run M s0 evs1) evs2 = s2 at hinv2 hs2 hsv2 hseen2
    have hseen : (s2.clients i).seen = s2.server.log.length := by rw [hseen2 i hi, hsv2]
    have hcount : countOwn i s2.server.log = (s0.sent i).length := by rw [hsv2, hfull1 i hi]
    have hsent : s2.sent i = s0.sent i := by rw [hs2, hs1]
    have hc := hinv2.client i
    have hacked : (s2.clients i).acked = (s0.sent i).length := by
      rw [hc.acked, hinv2.id i, hseen, List.take_length, hcount]
    have hpend : (s2.clients i).pending = [] := by
      rw [hc.pending, hsent, hacked, List.drop_length]
    refine ⟨hpend, hseen, ?_, hinv2.caught_up i hseen hpend⟩
    have := hinv2.ownMsgs i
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
entries holds on every client's screen after every schedule, whatever strings the users logged. -/
theorem Sys.wire_screen_inv (M : Machine σ μ) (C : Codec μ) (P : σ → Prop) (hP : ∀ es, P (M.run M.init es))
    (evs : List (Ev String)) (i : Nat) :
    P (((Sys.run (M.wire C) (Sys.init (M.wire C)) evs).clients i).view (M.wire C)) :=
  Sys.screen_inv (M.wire C) P (wire_inv M C P hP) evs i

/-- With a codec that round-trips on `m`, the string a tab logs for `m` does what `m` does,
whoever sent it. (Agreement does not need this: every tab applies the same string. It is about
what the sender meant.) -/
theorem wire_step_enc (M : Machine σ μ) (C : Codec μ) (m : μ) (h : C.dec (C.enc m) = some m)
    (who : Nat) (s : σ) : (M.wire C).step who (C.enc m) s = M.step who m s := by
  simp [Machine.wire, h]

/-! ## Axiom audit (checked on every build) -/

/-- info: 'LeanUI.Sync.Sys.inv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.inv_run
/-- info: 'LeanUI.Sync.Sys.screen_eq_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.screen_eq_run
/-- info: 'LeanUI.Sync.Sys.screen_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.screen_inv
/-- info: 'LeanUI.Sync.Sys.log_exactly_once' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.log_exactly_once
/-- info: 'LeanUI.Sync.Sys.nothing_lost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.nothing_lost
/-- info: 'LeanUI.Sync.Sys.agree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.agree
/-- info: 'LeanUI.Sync.Sys.can_converge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.can_converge
/-- info: 'LeanUI.Sync.Sys.Inv.outbox_genuine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Sys.Inv.outbox_genuine
/-- info: 'LeanUI.Sync.Server.submit_ownOps_of_ne' depends on axioms: [propext] -/
#guard_msgs in #print axioms Server.submit_ownOps_of_ne
/-- info: 'LeanUI.Sync.wire_inv' depends on axioms: [propext] -/
#guard_msgs in #print axioms wire_inv
/-- info: 'LeanUI.Sync.Sys.wire_screen_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sys.wire_screen_inv

end LeanUI.Sync
