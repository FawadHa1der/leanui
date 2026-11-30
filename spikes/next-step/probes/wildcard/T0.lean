import TodoMVC
import Roster
import RosterProofs
open LeanUI

#check @TodoMVC.view
#print axioms Roster.Proofs.steps_inv
example : (TodoMVC.init "").1.nextId = 1 := rfl
#print LeanUI.Html.force
#print LeanUI.keyedLazy
