module
public import LeanUI.Sync.Sequencer
public import LeanUI.Proofs.Sync
/-!
# The sequencer a server runs does what the model does

`LeanUI.Sync.Sequencer` keeps the log in an array and each client's next sequence number in a
hash map. Proved here, with no `sorry` and only the standard axioms: fed the same submissions in
the same order, it holds the log the model (`LeanUI.Sync.Server`) holds and answers with the same
slices.

* `Sequencer.Refines`: the array is the model's list, and the table holds the model's counts.
* `Sequencer.refines_submit`, `Sequencer.refines_slice`: one submission keeps that; a slice is
  the model's slice.
* `Sequencer.log_eq`, `Sequencer.slice_eq`: so after any list of submissions, from empty, the log
  and every slice are the model's.

Proved about the definitions. That the compiled `Std.HashMap` and `Array` compute what their
definitions say is trusted, as for any compiled Lean code (`tests/Sync.lean` runs both
sequencers side by side).
-/
@[expose] public section
namespace LeanUI.Sync

variable {μ : Type}

/-- The sequencer holds the model's log, and its table holds the model's counts. -/
structure Sequencer.Refines (q : Sequencer μ) (sv : Server μ) : Prop where
  log : q.log.toList = sv.log
  next : ∀ i, q.next.getD i 0 = countOwn i sv.log

theorem Sequencer.refines_empty : ({} : Sequencer μ).Refines ({} : Server μ) :=
  ⟨rfl, fun i => by simp [countOwn, ownEntries]⟩

theorem Sequencer.refines_submit {q : Sequencer μ} {sv : Server μ} (h : q.Refines sv) (op : Op μ) :
    (q.submit op).Refines (sv.submit op) := by
  unfold Sequencer.submit Server.submit
  rw [h.next op.client]
  split
  · next hseq =>
    refine ⟨by simp [h.log], fun i => ?_⟩
    rw [Std.HashMap.getD_insert, countOwn_append]
    by_cases hi : op.client = i
    · subst hi
      simp [countOwn, ownEntries, hseq]
    · have : (op.client == i) = false := by simpa using hi
      simp [this, countOwn, ownEntries, hi, h.next i]
  · exact h

theorem Sequencer.refines_slice {q : Sequencer μ} {sv : Server μ} (h : q.Refines sv) (start n : Nat) :
    q.slice start n = sv.slice start n := by
  simp only [Sequencer.slice, Server.slice, Array.toList_extract, List.extract_eq_take_drop, h.log]
  congr 1; omega

theorem Sequencer.refines_submits (ops : List (Op μ)) {q : Sequencer μ} {sv : Server μ} (h : q.Refines sv) :
    (ops.foldl Sequencer.submit q).Refines (ops.foldl Server.submit sv) := by
  induction ops generalizing q sv with
  | nil => exact h
  | cons op rest ih => exact ih (refines_submit h op)

/-- **Same log.** After any list of submissions, in the same order, the sequencer's log is the
model's. -/
theorem Sequencer.log_eq (ops : List (Op μ)) :
    (ops.foldl Sequencer.submit {}).log.toList = (ops.foldl Server.submit {}).log :=
  (refines_submits ops refines_empty).log

/-- **Same replies.** After any list of submissions, every slice is the model's slice. -/
theorem Sequencer.slice_eq (ops : List (Op μ)) (start n : Nat) :
    (ops.foldl Sequencer.submit {}).slice start n = (ops.foldl Server.submit {}).slice start n :=
  refines_slice (refines_submits ops refines_empty) start n

/-! ## Axiom audit (checked on every build) -/

/-- info: 'LeanUI.Sync.Sequencer.log_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sequencer.log_eq
/-- info: 'LeanUI.Sync.Sequencer.slice_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Sequencer.slice_eq

end LeanUI.Sync
