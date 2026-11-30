module
public import Roster
public import RosterProofs
public import LeanUI.Proofs.Screen
/-!
# What the Roster screen shows (spike)
-/
@[expose] public section
namespace Roster.Screen
open LeanUI LeanUI.Screen Roster Roster.Proofs

/-- The model after any messages, from the first preset. -/
def run (msgs : List Msg) : Model := msgs.foldl (fun m msg => step msg m) init

/-! ## The result panel is the only node with id `result` -/

theorem proved_noId : ∀ e ∈ nodes (proved : Html Msg), attr? "id" e = none := by
  unfold proved Guarantee
  screen_simp []

theorem grid_noId (p : Problem) (res : Result) : ∀ e ∈ nodes (grid p res), attr? "id" e = none := by
  unfold grid cell
  screen_simp []

theorem notaryView_noResult (n : Notary) : ∀ e ∈ nodes (notaryView n), attr? "id" e ≠ some "result" := by
  unfold notaryView
  cases n <;> screen_simp []

theorem resultView_id (m : Model) :
    ∀ e ∈ nodes (resultView m), attr? "id" e = some "result" → e = resultView m := by
  unfold resultView
  cases m.result <;> screen_simp []
  exact fun e he hid => absurd hid (notaryView_noResult _ e he)

/-- Wherever the view puts it: a node with id `result` is the result panel. -/
theorem result_panel (m : Model) : ∀ e ∈ nodes (view m), attr? "id" e = some "result" → e = resultView m := by
  unfold view
  screen_simp []
  and_intros
  all_goals first
    | exact resultView_id m
    | exact fun e he hid => by simp [grid_noId _ _ e he] at hid
    | exact fun e he hid => by simp [proved_noId e he] at hid

/-- And it is on screen, with that id: the statements below are not about nothing. -/
theorem result_panel_shown (m : Model) : resultView m ∈ nodes (view m) ∧ attr? "id" (resultView m) = some "result" := by
  constructor
  · have hself : resultView m ∈ nodes (resultView m) := by
      unfold resultView; cases m.result <;> simp [mem_nodes_elem]
    unfold view
    exact mem_nodes_elem.2 (.inr ⟨by simp [isVoid_eq], _, by simp, hself⟩)
  · unfold resultView; cases m.result <;> simp

/-- The panel's class says which kind of result the model holds. -/
theorem resultView_class (m : Model) :
    attr? "class" (resultView m) = some (match m.result with
      | .none => "result" | .staffed _ => "result staffed"
      | .impossible _ => "result impossible" | .rejected .. => "result rejected") := by
  unfold resultView
  cases m.result <;> simp

/-- THE SCREEN THEOREM. After any sequence of messages, for any node of the page with id `result`,
wherever it is: if its class is `result staffed`, a valid roster exists for the problem on screen;
if its class is `result impossible`, none does. -/
theorem screen_sound (msgs : List Msg) (e : Html Msg) (he : e ∈ nodes (view (run msgs)))
    (hid : attr? "id" e = some "result") :
    (attr? "class" e = some "result staffed" → ∃ r, (run msgs).problem.Valid r) ∧
    (attr? "class" e = some "result impossible" → ¬ ∃ r, (run msgs).problem.Valid r) := by
  have inv : Inv (run msgs) := steps_inv msgs
  rw [result_panel _ e he hid, resultView_class]
  generalize run msgs = m at *
  cases hr : m.result with
  | staffed r => exact ⟨fun _ => ⟨r, inv.1 r hr⟩, by simp⟩
  | impossible T => exact ⟨by simp, fun _ => inv.2 T hr⟩
  | _ => simp

/-- info: 'Roster.Screen.screen_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms screen_sound

/-! ## The grid: a tick is shown only where a valid roster puts someone

The cell is named by what it does, not by where it is: the node whose click sends `.toggle i s`. -/

/-- What cell (i, s) shows when the result is `res`. -/
def works (res : Result) (i s : Nat) : Bool :=
  ((match res with | .staffed r => some r | _ => none).bind (·[i]?) |>.join) == some s

theorem cell_toggle (p : Problem) (i s : Nat) (w hl : Bool) (i' s' : Nat) (payload : String) :
    ∀ e ∈ nodes (cell p i s w hl), Fires e "click" payload (.toggle i' s') →
      i' = i ∧ s' = s ∧ texts e = [if w then "✓" else ""] := by
  unfold cell
  screen_simp []
  intros; simp [texts, nodes_elem, isVoid_eq]

/-- The only text in a cell is its tick, or nothing. -/
theorem cell_texts (p : Problem) (i s : Nat) (w hl : Bool) :
    ∀ e ∈ nodes (cell p i s w hl), ∀ t ∈ texts e, t = if w then "✓" else "" := by
  unfold cell
  intro e he
  simp [mem_nodes_elem, isVoid_eq] at he
  rcases he with rfl | rfl | rfl <;> simp [texts, nodes_elem, isVoid_eq]

/-- In the grid, the only nodes whose click toggles (i, s) are in cell (i, s), which is in range. -/
theorem grid_toggle (p : Problem) (res : Result) (i s : Nat) (payload : String) (Q : Html Msg → Prop)
    (hQ : ∀ hl, ∀ e ∈ nodes (cell p i s (works res i s) hl), i < p.people.length → s < p.shifts.length → Q e) :
    ∀ e ∈ nodes (grid p res), Fires e "click" payload (.toggle i s) → Q e := by
  unfold grid
  screen_simp []
  intro i' hi' s' hs' e he hf
  obtain ⟨rfl, rfl, -⟩ := cell_toggle _ _ _ _ _ _ _ _ e he hf
  exact hQ _ e he hi' hs'

theorem notaryView_noToggle (n : Notary) (i s : Nat) (payload : String) :
    ∀ e ∈ nodes (notaryView n), ¬ Fires e "click" payload (.toggle i s) := by
  unfold notaryView
  cases n <;> screen_simp []

theorem resultView_noToggle (m : Model) (i s : Nat) (payload : String) :
    ∀ e ∈ nodes (resultView m), ¬ Fires e "click" payload (.toggle i s) := by
  unfold resultView
  cases m.result <;> screen_simp []
  exact notaryView_noToggle _ _ _ _

theorem proved_inert : ∀ e ∈ nodes (proved : Html Msg), ∀ event, on? event e = none := by
  unfold proved Guarantee
  screen_simp []

/-- Wherever the view puts it: a node whose click toggles (i, s) is in the grid's cell (i, s). -/
theorem toggle_cell (m : Model) (i s : Nat) (payload : String) (Q : Html Msg → Prop)
    (hQ : ∀ hl, ∀ e ∈ nodes (cell m.problem i s (works m.result i s) hl),
      i < m.problem.people.length → s < m.problem.shifts.length → Q e) :
    ∀ e ∈ nodes (view m), Fires e "click" payload (.toggle i s) → Q e := by
  unfold view
  screen_simp []
  and_intros
  all_goals first
    | exact fun e he hf => absurd hf (resultView_noToggle _ _ _ _ e he)
    | exact grid_toggle _ _ _ _ _ _ hQ
    | exact fun e he hf => by simp [Fires, proved_inert e he] at hf
    | trace_state

/-- TICKS. After any sequence of messages, for any node of the page whose click toggles person `i`,
shift `s`, wherever it is: if it shows ✓, then a roster exists that is valid for the problem on
screen and has person `i` on shift `s`, which `i` can do. -/
theorem tick_sound (msgs : List Msg) (i s : Nat) (payload : String) (e : Html Msg)
    (he : e ∈ nodes (view (run msgs))) (hf : Fires e "click" payload (.toggle i s)) (ht : "✓" ∈ texts e) :
    ∃ r, (run msgs).problem.Valid r ∧ r[i]? = some (some s) ∧ (run msgs).problem.canWork i s = true := by
  have inv : Inv (run msgs) := steps_inv msgs
  generalize run msgs = m at *
  revert ht
  refine toggle_cell m i s payload (fun e => "✓" ∈ texts e → _) ?_ e he hf
  intro hl e he _ _ ht
  have hw : works m.result i s = true := by
    have := cell_texts _ _ _ _ _ e he _ ht
    cases hw : works m.result i s with
    | true => rfl
    | false => simp [hw] at this
  cases hr : m.result with
  | staffed r =>
    have hv := inv.1 r hr
    have hri : r[i]? = some (some s) := by
      simp only [works, hr, Option.bind_some] at hw
      cases h : r[i]? with
      | none => simp [h] at hw
      | some o => simp [h] at hw; simp [hw]
    exact ⟨r, hv, hri, hv.2.1 i s hri⟩
  | _ => simp [works, hr] at hw

/-- info: 'Roster.Screen.tick_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms tick_sound

end Roster.Screen
