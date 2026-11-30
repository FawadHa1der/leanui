module
public import TodoMVC
public import TodoMVCProofs
public import LeanUI.Proofs.Screen
import all LeanUI.Router
/-!
# What the TodoMVC screen offers (spike)
-/
@[expose] public section
namespace TodoMVC.Screen
open LeanUI LeanUI.Screen TodoMVC

/-- What a row's listeners can send: about its own todo only, and the edit box's messages only
while it has one. -/
def RowMsg (t : Todo) (d : Option String) (msg : Msg) : Prop :=
  msg = .destroy t.id ∨ (∃ b, msg = .toggle t.id b) ∨ msg = .edit t.id ∨
    (d.isSome ∧ ((∃ s, msg = .draft s) ∨ (∃ k, msg = .editKey k) ∨ msg = .commit))

theorem viewTodo_sends (t : Todo) (d : Option String) :
    ∀ e ∈ nodes (viewTodo t d), ∀ l ∈ listeners e, ∀ payload msg, l.2.decode payload = some msg → RowMsg t d msg := by
  unfold viewTodo RowMsg
  cases d <;> screen_simp [] <;> exact fun _ => (Decidable.em _).symm

/-- Everything a listener on the TodoMVC screen can send. -/
def Offered (m : Model) (msg : Msg) : Prop :=
  (∃ s, msg = .field s) ∨ msg = .newKey "Enter" ∨ (∃ b, msg = .toggleAll b) ∨ msg = .clearCompleted ∨
    ∃ t ∈ m.todos.toList, visible m.filter t = true ∧
      RowMsg t (if m.editing == some t.id then some m.draft else none) msg

/-- NO DANGLING LISTENER: whatever the model, whatever the event and its payload, a listener on the
TodoMVC screen sends only: the new-todo field's text, Enter in it, toggle-all, clear-completed, or
a message about a todo that is in the list and shown under the current filter (delete it, toggle
it, start editing it; the edit box's messages only for the todo being edited). In particular the
screen's listeners never send `.urlChanged` or `.loaded`. -/
theorem sends_view (m : Model) (msg : Msg) (h : Sends (view m) msg) : Offered m msg := by
  refine Sends.of_listeners (P := Offered m) ?_ h
  unfold view filterLink Offered
  screen_simp [Router.link]
  refine ⟨fun _ p => .inl (Decidable.em _).symm, ?_⟩
  intro _ t ht hv e he ev hd hl payload msg hdec
  exact .inr (.inr (.inr (.inr ⟨t, ht, hv, viewTodo_sends t _ e he (ev, hd) hl payload msg hdec⟩)))

/-- info: 'TodoMVC.Screen.sends_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sends_view

/-- And the delete button does what it says: the target is gone, every other todo is still there. -/
theorem destroy_exact (m : Model) (i : Nat) (t : Todo) :
    t ∈ (step (.destroy i) m).todos.toList ↔ t ∈ m.todos.toList ∧ t.id ≠ i := by
  simp [step, remove]

end TodoMVC.Screen
