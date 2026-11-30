import TodoMVC
import Bench
import Life
open LeanUI

/-! Probe: "a lazy node cannot go stale" as a theorem about the app's view.
The diff skips a lazy subtree when its key and deps equal the mounted one's (LeanUI/Html.lean:139-144
states the obligation in prose). Faithful = equal (key, deps) give an equal subtree, handlers included. -/

#check @Nat.repr_inj

theorem toDep_bool_inj (a b : Bool) (h : (toDep a : Dep) = toDep b) : a = b := by
  cases a <;> cases b <;> simp_all [toDep, Dep.boolTrue, Dep.boolFalse]

theorem toDep_optStr_inj (a b : Option String) (h : (toDep a : Dep) = toDep b) : a = b := by
  cases a <;> cases b <;> simp_all [toDep, Dep.optNone]

namespace TodoMVC
/-- TodoMVC's row (examples/TodoMVC.lean:191): key = the id, deps = (title, completed, draft). -/
theorem row_faithful (t t' : Todo) (d d' : Option String)
    (hk : toString t.id = toString t'.id)
    (hd : (toDep (t.title, t.completed, d) : Dep) = toDep (t'.title, t'.completed, d')) :
    viewTodo t d = viewTodo t' d' := by
  have hid : t.id = t'.id := by simpa using hk
  simp only [toDep, Dep.pair.injEq, Dep.str.injEq] at hd
  obtain ⟨ht, hc, hdr⟩ := hd
  have hc := toDep_bool_inj _ _ hc
  have hdr := toDep_optStr_inj _ _ hdr
  cases t; cases t'; simp_all

/-- info: 'TodoMVC.row_faithful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms row_faithful

/-- The same row with a stale-deps bug (the draft left out of the deps): NOT faithful, and Lean
exhibits the two states that would show the wrong text in the edit box. -/
example : ∃ (t : Todo) (d d' : Option String),
    (toDep (t.title, t.completed) : Dep) = toDep (t.title, t.completed) ∧ viewTodo t d ≠ viewTodo t d' := by
  refine ⟨⟨1, "a", false⟩, none, some "x", rfl, ?_⟩
  simp [viewTodo]
end TodoMVC

/-! The generic bridge the Diff would need (statement only: `LeanUI.patch` is `partial`, 40 partial
defs in LeanUI/Diff.lean, so nothing about it can be proved today). -/
namespace LeanUI
/-- Every lazy node met while forcing `new` against `old` is faithful. For an app this is a finite list of
per-call-site obligations like `row_faithful`. -/
def LazyFaithfulAt {Msg : Type} (k : Option String) (deps : Dep) (r r' : Unit → Html Msg) : Prop := r () = r' ()
end LeanUI

/-! The Editor's histogram (examples/Editor.lean:811): `memo m.compVersion fun _ => histogramView m.hist`
is faithful only under a state invariant: `hist` changes only when `compVersion` does. Stated against
the real update (826-line app); not attempted in the time-box. -/
