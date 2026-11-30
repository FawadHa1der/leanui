import Replay
import TodoMVCProofs
/-!
Probe: the existing TodoMVC theorem (`steps_inv`: ids stay duplicate-free under every list of
messages) becomes a theorem about every screen of a shared TodoMVC, with no new proof about the app.
-/
open Probe.Replay

def todoMachine (url : String) : Machine TodoMVC.Model TodoMVC.Msg :=
  { init := (TodoMVC.init url).1, step := TodoMVC.step }

/-- On every client, at every moment (whatever it has received, whatever is pending), the keyed
list's keys are duplicate-free: the precondition of `LeanUI.Proofs.Keyed.plan_correct`. -/
theorem shared_todomvc_keys_unique (url : String) (log : List (Op TodoMVC.Msg)) (sent : List TodoMVC.Msg)
    (c : Client TodoMVC.Model TodoMVC.Msg) (h : c.Inv (todoMachine url) log sent) :
    TodoMVC.Proofs.Inv (c.view (todoMachine url)) :=
  Client.view_inv (todoMachine url) TodoMVC.Proofs.Inv
    (fun ms => TodoMVC.Proofs.steps_inv ms url) log sent c h

#print axioms shared_todomvc_keys_unique
