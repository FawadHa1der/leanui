module
public import Std.Data.HashMap
public import LeanUI.Proofs.Sync
/-!
# The sequencer as it should run (spike)

`LeanUI.Sync.Server` is the model: a list, and each submission recounts the sender's entries. This
is the same sequencer with the log in an array and each client's next sequence number in a hash
map, proved to do exactly what the model does (`refines_submit`, `refines_slice`): so everything
proved about the model's log holds for this one's. Native only (it imports `Std`).
-/
@[expose] public section
namespace LeanUI.Sync

variable {μ : Type}

structure FastServer (μ : Type) where
  log : Array (Op μ) := #[]
  next : Std.HashMap Nat Nat := {}

def FastServer.submit (f : FastServer μ) (op : Op μ) : FastServer μ :=
  if op.seq = f.next.getD op.client 0 then
    { log := f.log.push op, next := f.next.insert op.client (op.seq + 1) }
  else f

def FastServer.slice (f : FastServer μ) (start n : Nat) : List (Op μ) :=
  (f.log.extract start (start + n)).toList

/-- The fast sequencer holds the model's log, and its table holds the model's counts. -/
structure Refines (f : FastServer μ) (s : Server μ) : Prop where
  log : f.log.toList = s.log
  next : ∀ i, f.next.getD i 0 = countOwn i s.log

theorem refines_new : Refines ({} : FastServer μ) ({} : Server μ) :=
  ⟨rfl, fun i => by simp [countOwn, ownOps]⟩

theorem refines_submit {f : FastServer μ} {s : Server μ} (h : Refines f s) (op : Op μ) :
    Refines (f.submit op) (s.submit op) := by
  unfold FastServer.submit Server.submit
  rw [h.next op.client]
  split
  · next hseq =>
    refine ⟨by simp [h.log], fun i => ?_⟩
    rw [Std.HashMap.getD_insert, countOwn_append]
    by_cases hi : op.client = i
    · subst hi
      simp [countOwn, ownOps, hseq]
    · have : (op.client == i) = false := by simpa using hi
      simp [this, countOwn, ownOps, hi, h.next i]
  · exact h

theorem refines_slice {f : FastServer μ} {s : Server μ} (h : Refines f s) (start n : Nat) :
    f.slice start n = s.slice start n := by
  simp only [FastServer.slice, Server.slice, Array.toList_extract, List.extract_eq_take_drop, h.log]
  congr 1; omega

/-- Any list of submissions: the fast sequencer and the model end with the same log. -/
theorem refines_submits (ops : List (Op μ)) {f : FastServer μ} {s : Server μ} (h : Refines f s) :
    Refines (ops.foldl FastServer.submit f) (ops.foldl Server.submit s) := by
  induction ops generalizing f s with
  | nil => exact h
  | cons op rest ih => exact ih (refines_submit h op)

/-- info: 'LeanUI.Sync.refines_submits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refines_submits
/-- info: 'LeanUI.Sync.refines_slice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms refines_slice

end LeanUI.Sync
