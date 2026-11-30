import Replay
open Probe.Replay

/-! Judge probe: two tabs of one browser that share a client id (the natural result of keeping the
id in localStorage). Uses the lens's proved functions unchanged. Machine: a list of strings. -/
def M : Machine (List String) String := { init := [], step := fun m s => s ++ [m] }

def demo : IO Unit := do
  let sv := Server.new M
  let tabA : Client (List String) String := Client.new M 7
  let tabB : Client (List String) String := Client.new M 7      -- same id
  let (tabA, opA) := tabA.act "milk (typed in tab A)"
  let (tabB, opB) := tabB.act "eggs (typed in tab B)"
  let sv := sv.submit M opA
  let sv := sv.submit M opB                                      -- same client, same seq 0: ignored
  let tabA := tabA.receive M 0 sv.log
  let tabB := tabB.receive M 0 sv.log
  IO.println s!"server state : {sv.state}"
  IO.println s!"tab A        : view {tabA.view M}, pending {tabA.pending}"
  IO.println s!"tab B        : view {tabB.view M}, pending {tabB.pending}"

#eval demo
