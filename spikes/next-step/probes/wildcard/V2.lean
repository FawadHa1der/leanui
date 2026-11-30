import TodoMVC
import Roster
import RosterProofs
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

end LeanUI.Screen

open LeanUI.Screen

-- what does the JSX expand to?
open LeanUI.Screen
namespace Roster.Screen
open Roster Roster.Proofs

/-- Locator: the result panel is the third child of the page, whatever the model. -/
theorem view_result (m : Model) : (kids (view m))[2]? = some (resultView m) := by
  simp [view, kids]

/-- The panel's class says which kind of result the model holds. -/
theorem resultView_class (m : Model) :
    rootAttr "class" (resultView m) = some (match m.result with
      | .none => "result" | .staffed _ => "result staffed"
      | .impossible _ => "result impossible" | .rejected .. => "result rejected") := by
  unfold resultView
  cases m.result <;> simp [rootAttr, attrOf]

theorem staffed_of_class (m : Model) (h : rootAttr "class" (resultView m) = some "result staffed") :
    ∃ r, m.result = .staffed r := by
  rw [resultView_class] at h
  cases hr : m.result <;> simp [hr] at h
  exact ⟨_, rfl⟩

theorem impossible_of_class (m : Model) (h : rootAttr "class" (resultView m) = some "result impossible") :
    ∃ T, m.result = .impossible T := by
  rw [resultView_class] at h
  cases hr : m.result <;> simp [hr] at h
  exact ⟨_, rfl⟩

def run (msgs : List Msg) : Model := msgs.foldl (fun m msg => step msg m) init

/-- THE SCREEN THEOREM. After any sequence of messages: if the page's result panel (third child of
`<main>`) carries class `result staffed`, a valid roster exists; if it carries `result impossible`,
none does. -/
theorem screen_sound (msgs : List Msg) (panel : Html Msg) (hp : (kids (view (run msgs)))[2]? = some panel) :
    (rootAttr "class" panel = some "result staffed" → ∃ r, (run msgs).problem.Valid r) ∧
    (rootAttr "class" panel = some "result impossible" → ¬ ∃ r, (run msgs).problem.Valid r) := by
  rw [view_result] at hp
  cases hp
  have inv := steps_inv msgs
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨r, hr⟩ := staffed_of_class _ h
    exact ⟨r, inv.1 r hr⟩
  · obtain ⟨T, hT⟩ := impossible_of_class _ h
    exact inv.2 T hT

/-- info: 'Roster.Screen.screen_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms screen_sound

/-! The naive statement "the words `Yes: this can be staffed.` are on screen only if a roster
exists" is FALSE: names are data, and a person can be called that. -/
def spoof : Model := { problem := { people := ["Yes: this can be staffed."], shifts := ["Bar"], need := [5], avail := [[false]] } }
#eval ((texts (view spoof)).contains "Yes: this can be staffed.", spoof.problem.checkRoster [none], spoof.problem.checkRoster [some 0])

/-! ## The grid: a tick is on screen exactly where the accepted roster puts someone -/

/-- The text a cell's button shows. -/
theorem cell_tick (p : Problem) (i s : Nat) (works hl : Bool) :
    texts (cell p i s works hl) = [if works then "✓" else ""] := by
  simp [cell, texts, flat, flatArr, flatList]

/-- Row `i` of the grid's body, cell `s` (the row's header is child 0). -/
def gridCell (g : Html Msg) (i s : Nat) : Option (Html Msg) := do
  let table ← (kids g)[0]?
  let tbody ← (kids table)[1]?
  let tr ← (kids tbody)[i]?
  (kids tr)[s + 1]?

theorem grid_cell (p : Problem) (res : Result) (i s : Nat) (hi : i < p.people.length) (hs : s < p.shifts.length) :
    ∃ hl, gridCell (grid p res) i s =
      some (cell p i s ((match res with | .staffed r => some r | _ => none).bind (·[i]?) |>.join |> (· == some s)) hl) := by
  refine ⟨((p.able (match res with | .impossible T => T | _ => [])).contains i &&
      (match res with | .impossible T => T | _ => []).contains s && p.canWork i s), ?_⟩
  simp only [grid, gridCell, kids]
  simp [hi, hs, Array.getElem?_append]
  rfl

/-- After any messages: a ✓ in cell (person i, shift s) means that person can do that shift, in a
roster that is valid for the problem on screen. -/
theorem tick_sound (msgs : List Msg) (i s : Nat) (c : Html Msg)
    (hi : i < (run msgs).problem.people.length) (hs : s < (run msgs).problem.shifts.length)
    (hc : gridCell (grid (run msgs).problem (run msgs).result) i s = some c) (ht : texts c = ["✓"]) :
    ∃ r, (run msgs).problem.Valid r ∧ r[i]? = some (some s) ∧ (run msgs).problem.canWork i s = true := by
  obtain ⟨hl, hg⟩ := grid_cell (run msgs).problem (run msgs).result i s hi hs
  rw [hg] at hc; cases hc
  rw [cell_tick] at ht
  have inv := steps_inv msgs
  change Inv (run msgs) at inv
  generalize run msgs = m at *
  cases hr : m.result with
  | staffed r =>
    simp [hr] at ht
    have hv := inv.1 r hr
    refine ⟨r, hv, ?_, ?_⟩
    · cases h : r[i]? with
      | none => simp [h] at ht
      | some o => simp [h] at ht; simp [ht]
    · apply hv.2.1 i s
      cases h : r[i]? with
      | none => simp [h] at ht
      | some o => simp [h] at ht; simp [ht]
  | _ => simp [hr] at ht

/-- info: 'Roster.Screen.tick_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tick_sound
end Roster.Screen
