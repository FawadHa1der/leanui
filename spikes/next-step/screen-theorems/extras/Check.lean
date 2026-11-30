import RosterScreen
import TodoMVCScreen
import LazyProofs
/-! Final check of the spike's claims: the statements as Lean prints them, and their axioms. -/
open LeanUI LeanUI.Screen
#check @Roster.Screen.result_panel
#check @Roster.Screen.result_panel_shown
#check @Roster.Screen.screen_sound
#check @Roster.Screen.tick_sound
#check @TodoMVC.Screen.sends_view
#print TodoMVC.Screen.Offered
#print TodoMVC.Screen.RowMsg
#check @TodoMVC.lazySafe
#check @Life.lazySafe
#print LeanUI.Screen.LazySafe
#print axioms Roster.Screen.result_panel
#print axioms Roster.Screen.result_panel_shown
#print axioms Roster.Screen.screen_sound
#print axioms Roster.Screen.tick_sound
#print axioms TodoMVC.Screen.sends_view
#print axioms TodoMVC.Screen.destroy_exact
#print axioms TodoMVC.lazySafe
#print axioms Life.lazySafe
-- the spoof from the probe, against this semantics: the text is on screen, no roster is valid,
-- and the panel (the node with id `result`) does not claim one
def spoof : Roster.Model := { problem := { people := ["Yes: this can be staffed."], shifts := ["Bar"], need := [5], avail := [[false]] } }
#eval ((texts (Roster.view spoof)).contains "Yes: this can be staffed.",
       spoof.problem.checkRoster [none], spoof.problem.checkRoster [some 0],
       (byId "result" (Roster.view spoof)).map (attr? "class"))
