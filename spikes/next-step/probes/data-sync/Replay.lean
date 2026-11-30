/-!
# Probe: shared Programs by deterministic replay

One server-ordered log; every client replays it and keeps its own unconfirmed messages on top.
Everything is generic in the machine (state `σ`, message `μ`, `step : μ → σ → σ`): the pure half of
a LeanUI `Program`.
-/
namespace Probe.Replay

structure Machine (σ μ : Type) where
  init : σ
  step : μ → σ → σ

variable {σ μ : Type}

def Machine.run (M : Machine σ μ) (s : σ) (ms : List μ) : σ := ms.foldl (fun s m => M.step m s) s

@[simp] theorem Machine.run_nil (M : Machine σ μ) (s : σ) : M.run s [] = s := rfl
@[simp] theorem Machine.run_cons (M : Machine σ μ) (s : σ) (m : μ) (ms : List μ) :
    M.run s (m :: ms) = M.run (M.step m s) ms := rfl
theorem Machine.run_append (M : Machine σ μ) (s : σ) (as bs : List μ) :
    M.run s (as ++ bs) = M.run (M.run s as) bs := by simp [Machine.run, List.foldl_append]

/-- A message as a client submits it: who sent it and the sender's own sequence number. -/
structure Op (μ : Type) where
  client : Nat
  seq : Nat
  msg : μ

/-! ## The server: a sequencer that applies each client's ops exactly once, in order -/

structure Server (σ μ : Type) where
  log : List (Op μ) := []
  state : σ
  /-- Per client: the next sequence number accepted. -/
  next : Nat → Nat := fun _ => 0

def Server.new (M : Machine σ μ) : Server σ μ := { state := M.init }

/-- A submission arrives (possibly a retry, possibly out of order). -/
def Server.submit (M : Machine σ μ) (sv : Server σ μ) (op : Op μ) : Server σ μ :=
  if op.seq = sv.next op.client then
    { log := sv.log ++ [op], state := M.step op.msg sv.state,
      next := fun i => if i = op.client then sv.next i + 1 else sv.next i }
  else sv

def msgs (l : List (Op μ)) : List μ := l.map (·.msg)
/-- The sequence numbers client `i` has in a log. -/
def seqsOf (i : Nat) (l : List (Op μ)) : List Nat := (l.filter (·.client = i)).map (·.seq)

structure Server.Inv (M : Machine σ μ) (sv : Server σ μ) : Prop where
  state : sv.state = M.run M.init (msgs sv.log)
  once : ∀ i, seqsOf i sv.log = List.range (sv.next i)

theorem Server.inv_new (M : Machine σ μ) : (Server.new M).Inv M :=
  ⟨rfl, fun _ => rfl⟩

/-- Whatever arrives (duplicates, stale retries, ops from the future), the state is the replay of
the log and every client's ops are in the log exactly once, in order, without gaps. -/
theorem Server.inv_submit (M : Machine σ μ) (sv : Server σ μ) (op : Op μ) (h : sv.Inv M) :
    (sv.submit M op).Inv M := by
  unfold Server.submit
  split
  · next hseq =>
    refine ⟨?_, fun i => ?_⟩
    · simp [msgs, h.state, Machine.run]
    · by_cases hi : i = op.client
      · subst hi
        simp [seqsOf, List.filter_append, List.range_succ, hseq]
        exact h.once _
      · have : ¬ op.client = i := fun e => hi e.symm
        simp [seqsOf, List.filter_append, hi, this]
        exact h.once i
  · exact h

/-- Any sequence of submissions at all. -/
theorem Server.inv_submits (M : Machine σ μ) (ops : List (Op μ)) :
    (ops.foldl (Server.submit M) (Server.new M)).Inv M := by
  suffices ∀ sv : Server σ μ, sv.Inv M → (ops.foldl (Server.submit M) sv).Inv M from this _ (Server.inv_new M)
  induction ops with
  | nil => intro sv h; exact h
  | cons op rest ih => intro sv h; exact ih _ (Server.inv_submit M sv op h)

/-! ## The client: confirmed state + pending messages -/

structure Client (σ μ : Type) where
  id : Nat
  /-- The replay of the first `seen` log entries. -/
  confirmed : σ
  seen : Nat := 0
  /-- How many of this client's own ops are among those entries. -/
  acked : Nat := 0
  /-- This client's messages that are not confirmed yet, oldest first; the first has sequence
  number `acked`. -/
  pending : List μ := []

def Client.new (M : Machine σ μ) (id : Nat) : Client σ μ := { id, confirmed := M.init }

/-- What the user sees: the confirmed state with the pending messages on top. -/
def Client.view (M : Machine σ μ) (c : Client σ μ) : σ := M.run c.confirmed c.pending

/-- The user does something: it shows at once, and the op goes to the server. -/
def Client.act (c : Client σ μ) (m : μ) : Client σ μ × Op μ :=
  ({ c with pending := c.pending ++ [m] }, { client := c.id, seq := c.acked + c.pending.length, msg := m })

def countOwn (i : Nat) (l : List (Op μ)) : Nat := (l.filter (·.client = i)).length

/-- A reply to a poll arrives: the log entries from index `from`. Replies may be stale, may overlap
what the client has, and may arrive twice; a reply that leaves a gap is ignored. -/
def Client.receive (M : Machine σ μ) (c : Client σ μ) («from» : Nat) (ops : List (Op μ)) : Client σ μ :=
  if «from» ≤ c.seen then
    let fresh := ops.drop (c.seen - «from»)
    let own := countOwn c.id fresh
    { c with confirmed := M.run c.confirmed (msgs fresh), seen := c.seen + fresh.length,
             acked := c.acked + own, pending := c.pending.drop own }
  else c

/-- What ties a client to a log. `sent` is a ghost: everything this client ever did, in order. -/
structure Client.Inv (M : Machine σ μ) (log : List (Op μ)) (sent : List μ) (c : Client σ μ) : Prop where
  seen_le : c.seen ≤ log.length
  confirmed : c.confirmed = M.run M.init (msgs (log.take c.seen))
  acked : c.acked = countOwn c.id (log.take c.seen)
  pending : c.pending = sent.drop c.acked

theorem countOwn_append (i : Nat) (a b : List (Op μ)) : countOwn i (a ++ b) = countOwn i a + countOwn i b := by
  simp [countOwn, List.filter_append]

theorem take_add_drop_take {α} (l : List α) (a n : Nat) : l.take (a + n) = l.take a ++ (l.drop a).take n := by
  rw [List.take_add]

/-- **Receive is safe for every reply.** If the reply is a genuine slice of the log (`ops` are the
`n` entries from `from`), then whatever the client already had, it ends at a later or equal
position, with the invariant. -/
theorem Client.inv_receive (M : Machine σ μ) (log : List (Op μ)) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M log sent) («from» n : Nat) :
    (c.receive M «from» ((log.drop «from»).take n)).Inv M log sent ∧
      c.seen ≤ (c.receive M «from» ((log.drop «from»).take n)).seen ∧
      (c.receive M «from» ((log.drop «from»).take n)).id = c.id := by
  unfold Client.receive
  split
  · next hle =>
    -- the fresh part is exactly the next `k` log entries after `seen`
    have hfresh : ((log.drop «from»).take n).drop (c.seen - «from»)
        = (log.drop c.seen).take (n - (c.seen - «from»)) := by
      rw [List.drop_take, List.drop_drop]
      congr 2; omega
    simp only [hfresh]
    generalize n - (c.seen - «from») = k
    have hlen : ((log.drop c.seen).take k).length = min k (log.length - c.seen) := by simp
    have htake : log.take (c.seen + ((log.drop c.seen).take k).length) = log.take c.seen ++ (log.drop c.seen).take k := by
      rw [List.take_add]; congr 1
      rw [hlen]; simp
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, trivial⟩
    · have := h.seen_le; simp only [hlen]; omega
    · simp only [htake, msgs, List.map_append, Machine.run_append]
      rw [h.confirmed]; rfl
    · simp only [htake, countOwn_append, h.acked]
    · simp only [h.pending, List.drop_drop]
    · simp
  · exact ⟨h, Nat.le_refl _, rfl⟩

theorem Client.inv_act (M : Machine σ μ) (log : List (Op μ)) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M log sent) (hs : c.acked ≤ sent.length) (m : μ) :
    (c.act m).1.Inv M log (sent ++ [m]) := by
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

/-- **What every client shows is a replay.** The optimistic view is the machine run from `init`
over (the log prefix it has) ++ (its unconfirmed messages). So a property proved of the machine
for *every list of messages* holds on every screen at every moment. -/
theorem Client.view_eq_run (M : Machine σ μ) (log : List (Op μ)) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M log sent) :
    c.view M = M.run M.init (msgs (log.take c.seen) ++ sent.drop c.acked) := by
  simp [Client.view, h.confirmed, h.pending, Machine.run_append]

theorem Client.view_inv (M : Machine σ μ) (P : σ → Prop) (hP : ∀ ms, P (M.run M.init ms))
    (log : List (Op μ)) (sent : List μ) (c : Client σ μ) (h : c.Inv M log sent) : P (c.view M) := by
  rw [Client.view_eq_run M log sent c h]; exact hP _

/-- **Convergence.** A client that has read the whole log and has nothing pending shows exactly
the server's state; so any two such clients show the same thing. -/
theorem Client.converged (M : Machine σ μ) (sv : Server σ μ) (hsv : sv.Inv M) (sent : List μ) (c : Client σ μ)
    (h : c.Inv M sv.log sent) (hseen : c.seen = sv.log.length) (hpend : c.pending = []) :
    c.view M = sv.state := by
  simp [Client.view, hpend, h.confirmed, hseen, hsv.state]

theorem Client.agree (M : Machine σ μ) (sv : Server σ μ) (hsv : sv.Inv M) (s₁ s₂ : List μ) (c₁ c₂ : Client σ μ)
    (h₁ : c₁.Inv M sv.log s₁) (h₂ : c₂.Inv M sv.log s₂)
    (e₁ : c₁.seen = sv.log.length) (e₂ : c₂.seen = sv.log.length) (p₁ : c₁.pending = []) (p₂ : c₂.pending = []) :
    c₁.view M = c₂.view M := by
  rw [Client.converged M sv hsv s₁ c₁ h₁ e₁ p₁, Client.converged M sv hsv s₂ c₂ h₂ e₂ p₂]

/-! ## When nothing jumps: commutation -/

/-- Two messages commute on every state. -/
def Commute (M : Machine σ μ) (a b : μ) : Prop := ∀ s, M.step a (M.step b s) = M.step b (M.step a s)

theorem run_step_comm (M : Machine σ μ) (a : μ) (bs : List μ) (h : ∀ b ∈ bs, Commute M a b) (s : σ) :
    M.run (M.step a s) bs = M.step a (M.run s bs) := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih =>
    simp only [Machine.run_cons]
    rw [← h b (by simp) s]
    exact ih (fun b' hb' => h b' (by simp [hb'])) _

theorem run_run_comm (M : Machine σ μ) (as bs : List μ) (h : ∀ a ∈ as, ∀ b ∈ bs, Commute M a b) (s : σ) :
    M.run (M.run s as) bs = M.run (M.run s bs) as := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
    simp only [Machine.run_cons]
    rw [ih (fun a' ha' => h a' (by simp [ha'])) _, run_step_comm M a bs (h a (by simp)) s]

/-- **No rollback.** If the entries that arrive are all other people's, and each commutes with
each pending message, the new view is the old view with their messages applied: nothing the user
did is undone or redone on screen. -/
theorem Client.receive_foreign (M : Machine σ μ) (c : Client σ μ) (ops : List (Op μ))
    (hforeign : ∀ o ∈ ops, o.client ≠ c.id)
    (hcomm : ∀ o ∈ ops, ∀ p ∈ c.pending, Commute M o.msg p) :
    (c.receive M c.seen ops).view M = M.run (c.view M) (msgs ops) := by
  have hown : countOwn c.id ops = 0 := by
    simp only [countOwn, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro o ho; simpa using hforeign o ho
  simp only [Client.receive, Nat.le_refl, ite_true, Nat.sub_self, List.drop_zero, Client.view, hown]
  exact run_run_comm M (msgs ops) c.pending (by
    intro a ha b hb
    simp only [msgs, List.mem_map] at ha
    obtain ⟨o, ho, rfl⟩ := ha
    exact hcomm o ho b hb) _

/-- **Acknowledgement is invisible.** When the entries that arrive are this client's own oldest
`k` pending messages, the view does not change at all. -/
theorem Client.receive_own (M : Machine σ μ) (c : Client σ μ) (ops : List (Op μ))
    (hown : ∀ o ∈ ops, o.client = c.id) (hmsgs : msgs ops = c.pending.take ops.length) :
    (c.receive M c.seen ops).view M = c.view M := by
  have hcount : countOwn c.id ops = ops.length := by
    simp only [countOwn]
    rw [List.filter_eq_self.2 (fun o ho => by simpa using hown o ho)]
  simp only [Client.receive, Nat.le_refl, ite_true, Nat.sub_self, List.drop_zero, Client.view, hcount, hmsgs]
  rw [← Machine.run_append, List.take_append_drop]

end Probe.Replay

open Probe.Replay in
#print axioms Server.inv_submits
open Probe.Replay in
#print axioms Client.inv_receive
open Probe.Replay in
#print axioms Client.receive_foreign
open Probe.Replay in
#print axioms Client.receive_own
open Probe.Replay in
#print axioms Client.agree
