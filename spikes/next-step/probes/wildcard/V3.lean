import TodoMVC
import Roster
import RosterProofs
import TodoMVCProofs
open LeanUI

namespace LeanUI.Screen
variable {Msg : Type}

/-- What a screen is made of, in document order, lazies forced. -/
inductive Item (Msg : Type) where
  | text (s : String)
  | elem (tag : String) (attrs : Array (Attr Msg))

mutual
def flat : Html Msg → List (Item Msg)
  | .text s => [.text s]
  | .elem _ tag attrs kids => .elem tag attrs :: flatArr kids
  | .lazy _ _ r => flat (r ())
def flatArr : Array (Html Msg) → List (Item Msg)
  | ⟨l⟩ => flatList l
def flatList : List (Html Msg) → List (Item Msg)
  | [] => []
  | k :: ks => flat k ++ flatList ks
end

#print axioms flat

def attrOf (name : String) (attrs : Array (Attr Msg)) : Option String :=
  attrs.findSome? fun | .attr n v => if n == name then some v else none | _ => none

/-- The root element's attribute. -/
def rootAttr (name : String) : Html Msg → Option String
  | .elem _ _ attrs _ => attrOf name attrs
  | _ => none

def kids : Html Msg → Array (Html Msg)
  | .elem _ _ _ ks => ks
  | _ => #[]

def texts (h : Html Msg) : List String := (flat h).filterMap fun | .text s => some s | _ => none



open LeanUI.Screen


theorem flatList_eq (l : List (Html Msg)) : flatList l = l.flatMap flat := by
  induction l with
  | nil => simp [flatList]
  | cons k ks ih => simp [flatList, ih]

theorem flatArr_eq (a : Array (Html Msg)) : flatArr a = a.toList.flatMap flat := by
  cases a; simp [flatArr, flatList_eq]

/-- Every message a click anywhere on this screen can send (lazies forced). -/
def clicks (h : Html Msg) : List Msg :=
  (flat h).flatMap fun
    | .elem _ attrs => attrs.toList.filterMap fun
        | .on "click" hd => hd.decode ""
        | _ => none
    | .text _ => []


def attrClicks (attrs : Array (Attr Msg)) : List Msg :=
  attrs.toList.filterMap fun
    | .on "click" hd => hd.decode ""
    | _ => none

@[simp] theorem clicks_text (s : String) : clicks (.text s : Html Msg) = [] := by simp [clicks, flat]
@[simp] theorem clicks_elem (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (ks : Array (Html Msg)) :
    clicks (.elem ns tag attrs ks) = attrClicks attrs ++ ks.toList.flatMap clicks := by
  simp only [clicks, flat, flatArr_eq, attrClicks, List.flatMap_cons, List.flatMap_assoc]
  rfl
@[simp] theorem clicks_lazy (k : Option String) (d : Dep) (r : Unit → Html Msg) :
    clicks (.lazy k d r) = clicks (r ()) := by simp [clicks, flat]

end LeanUI.Screen
open LeanUI.Screen

namespace TodoMVC.Screen
open TodoMVC TodoMVC.Proofs

/-- A row's clicks: only its own delete button. -/
theorem clicks_viewTodo (t : Todo) (d : Option String) : clicks (viewTodo t d) = [.destroy t.id] := by
  cases d <;> simp [viewTodo, clicks, flat, flatArr, flatList, Attr.checked, Attr.onCheck, Attr.onDblClick, Attr.onClick,
    Attr.cls, Attr.value, Attr.onInput, Attr.onKeyDown, Attr.onBlur, Attr.classes]

/-- NO DANGLING BUTTON: whatever the model, every click the screen offers either clears the completed
todos or deletes a todo that is in the list (and is shown under the current filter). -/
theorem clicks_view (m : Model) (msg : Msg) (h : msg ∈ clicks (view m)) :
    msg = .clearCompleted ∨ ∃ t ∈ m.todos.toList, visible m.filter t = true ∧ msg = .destroy t.id := by
  simp only [view, filterLink, Router.link, keyedLazy] at h
  repeat' split at h
  all_goals
    simp [attrClicks, Attr.onCheck, Attr.onClick, Attr.onInput, Attr.onKeyDown, Attr.cls,
      clicks_viewTodo, LeanUI.text] at h
  all_goals first
    | (rcases h with ⟨_, ⟨t, ⟨ht, hv⟩, rfl⟩, hmsg⟩ | h
       · exact .inr ⟨t, by simpa using ht, hv, by simpa [clicks_viewTodo] using hmsg⟩
       · exact .inl h)
    | (rcases h with ⟨_, ⟨t, ⟨ht, hv⟩, rfl⟩, hmsg⟩
       exact .inr ⟨t, by simpa using ht, hv, by simpa [clicks_viewTodo] using hmsg⟩)
    | exact .inl h
    | (trace_state; sorry)

/-- info: 'TodoMVC.Screen.clicks_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clicks_view

/-- And the button does what it says: after a click the screen offers, a todo that was not the
target is still there, unchanged, and the target is gone. -/
theorem destroy_exact (m : Model) (i : Nat) (t : Todo) :
    t ∈ (step (.destroy i) m).todos.toList ↔ t ∈ m.todos.toList ∧ t.id ≠ i := by
  simp [step, remove]

end TodoMVC.Screen
