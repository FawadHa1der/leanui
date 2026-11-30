module
public import Roster
public import RosterProofs
public import LeanUI.Proofs.Screen
public section
namespace Roster.Screen
open LeanUI LeanUI.Screen Roster Roster.Proofs

theorem cell_toggle (p : Problem) (i s : Nat) (w hl : Bool) (i' s' : Nat) (payload : String) :
    ∀ e ∈ nodes (cell p i s w hl), Fires e "click" payload (.toggle i' s') →
      i' = i ∧ s' = s ∧ texts e = [if w then "✓" else ""] := by
  unfold cell
  screen_simp []
  intros; simp [texts, nodes_elem, isVoid_eq]

def works (res : Result) (i s : Nat) : Bool :=
  ((match res with | .staffed r => some r | _ => none).bind (·[i]?) |>.join) == some s

theorem grid_toggle (p : Problem) (res : Result) (i s : Nat) (payload : String) :
    ∀ e ∈ nodes (grid p res), Fires e "click" payload (.toggle i s) →
      i < p.people.length ∧ s < p.shifts.length ∧ texts e = [if works res i s then "✓" else ""] := by
  unfold grid
  screen_simp []
  trace_state
  sorry
end Roster.Screen
