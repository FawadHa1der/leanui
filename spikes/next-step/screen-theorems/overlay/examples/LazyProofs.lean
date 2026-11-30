module
public import TodoMVC
public import Bench
public import Life
public import LeanUI.Proofs.Lazy
import all LeanUI.Router
import Std.Data.String.ToNat
import all Life
/-!
# The lazy nodes of the examples cannot go stale (spike): TodoMVC, Bench, Life
-/
@[expose] public section
open LeanUI LeanUI.Screen

namespace TodoMVC

/-- TodoMVC's row (`view`): equal key (the id) and equal deps (title, completed, draft) give an
equal row, handlers included. -/
theorem row_faithful (t t' : Todo) (d d' : Option String)
    (hk : toString t.id = toString t'.id)
    (hd : (toDep (t.title, t.completed, d) : Dep) = toDep (t'.title, t'.completed, d')) :
    viewTodo t d = viewTodo t' d' := by
  have hid : t.id = t'.id := Nat.repr_injective (by simpa using hk)
  simp only [toDep_pair, Dep.pair.injEq] at hd
  obtain ⟨ht, hc, hdr⟩ := hd
  have ht := toDep_str_inj ht
  have hc := toDep_bool_inj hc
  have hdr := toDep_optStr_inj hdr
  cases t; cases t'; simp_all

/-- Every lazy node of the TodoMVC view, wherever it is, is a row: key = the id, deps = (title,
completed, draft), rendering `viewTodo`. -/
theorem lazies_view (m : Model) (Q : Option String × Dep × Html Msg → Prop)
    (hQ : ∀ (t : Todo) (d : Option String), Q (some (toString t.id), toDep (t.title, t.completed, d), viewTodo t d)) :
    ∀ l ∈ lazies (view m), Q l := by
  have row : ∀ (t : Todo) (d : Option String), ∀ l ∈ lazies (viewTodo t d), Q l := by
    intro t d
    unfold viewTodo
    cases d <;> lazy_simp []
  unfold view filterLink
  lazy_simp [Router.link]
  intro a a1 b _ x t _ _ hx hl
  subst hx
  simp only [lazies_lazy, List.mem_cons] at hl
  rcases hl with h | h
  · rw [h]; exact hQ t _
  · exact row t _ _ h

/-- NO STALE ROW: any two lazy nodes of the TodoMVC view, in any two models, with equal key and
equal dependencies render the same subtree. -/
theorem lazySafe : LazySafe view := by
  intro m m' l hl
  refine lazies_view m (fun l => ∀ l' ∈ lazies (view m'), l.1 = l'.1 → l.2.1 = l'.2.1 → l.2.2 = l'.2.2) ?_ l hl
  intro t d
  refine lazies_view m' _ ?_
  intro t' d' hk hd
  exact row_faithful t t' d d' (by simpa using hk) hd

/-- info: 'TodoMVC.lazySafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lazySafe
end TodoMVC

namespace Life
/-- Life's rows are functions of their dependency alone. -/
theorem lazies_view (m : Model) (Q : Option String × Dep × Html Msg → Prop)
    (hQ : ∀ bits : UInt64, Q (none, toDep bits, row bits)) :
    ∀ l ∈ lazies (view m), Q l := by
  have hrow : ∀ bits : UInt64, ∀ l ∈ lazies (row bits), Q l := by
    intro bits
    unfold row
    lazy_simp []
    intro a a1 b x _ hx; split at hx <;> simp at hx
  unfold view
  lazy_simp []
  intro k d b y _ h
  rcases h with ⟨rfl, rfl, rfl⟩ | h
  · exact hQ _
  · exact hrow _ _ h

theorem lazySafe : LazySafe view := by
  intro m m' l hl
  refine lazies_view m (fun l => ∀ l' ∈ lazies (view m'), l.1 = l'.1 → l.2.1 = l'.2.1 → l.2.2 = l'.2.2) ?_ l hl
  intro bits
  refine lazies_view m' _ ?_
  intro bits' _ hd
  rw [toDep_u64_inj hd]

/-- info: 'Life.lazySafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lazySafe
end Life
