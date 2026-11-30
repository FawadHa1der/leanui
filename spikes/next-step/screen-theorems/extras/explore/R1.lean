module
public import Roster
public import RosterProofs
public import LeanUI.Proofs.Screen
import all LeanUI.Html
public section
namespace Roster.Screen
open LeanUI LeanUI.Screen Roster Roster.Proofs

theorem proved_noId : ∀ e ∈ nodes (proved : Html Msg), attr? "id" e = none := by
  unfold proved Guarantee
  simp [forall_nodes_elem, forall_nodes_text, isVoid_eq, voidElements, attr?]

theorem result_panel (m : Model) : ∀ e ∈ nodes (view m), attr? "id" e = some "result" → e = resultView m := by
  unfold view
  simp only [forall_nodes_elem, forall_nodes_text, isVoid_eq, voidElements]
  simp [attr?]
  trace_state
  sorry
end Roster.Screen
