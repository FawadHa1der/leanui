import LeanUI
import LeanUI.Testing.Harness
import LeanUI.Proofs.Screen
import Roster
import RosterProofs
open LeanUI LeanUI.Testing LeanUI.Screen

/-! Spike: a differential test of the screen semantics (`nodes`, `attr?`, `on?`) against the engine.
The Roster program runs against the DOM model (real diff, real command buffers); a pseudo-random
user clicks listeners. Before each click: the semantics' reading of `view m` must equal the DOM
model's nodes, in order (tags, attributes, texts, which events have a listener). The click's
message is taken from the semantics (`on?` of the node at the same index) and mirrored on the
model, so a wrong `on?` shows up as a differing DOM on the next step. Tested, not proved. -/

/-- What the semantics says is on screen: one line per node. -/
def semLines (h : Html Roster.Msg) : List String :=
  (nodes h).map fun e => match e with
    | .text s => "#text " ++ s
    | .elem _ tag attrs _ =>
      let names := (attrs.toList.filterMap fun | .attr n _ => some n | _ => none).eraseDups
      let kv := names.map fun n => s!"{n}={(attr? n e).getD "?"}"
      let evs := (attrs.toList.filterMap fun | .on ev _ => some ev | _ => none).eraseDups
      tag ++ " " ++ " ".intercalate (kv.toArray.qsort (· < ·)).toList ++ " | " ++ " ".intercalate (evs.toArray.qsort (· < ·)).toList
    | .lazy .. => "LAZY?"

/-- What the DOM model holds after the real diff: one line per node, pre-order. -/
def domLines (d : Dom) (root : UInt32) : List String :=
  (d.preorderOf root).toList.map fun h =>
    let n := d.get h
    if n.isText then "#text " ++ n.text
    else n.tag ++ " " ++ " ".intercalate ((n.attrs.map fun (k, v) => s!"{k}={v}").qsort (· < ·)).toList ++ " | " ++
      " ".intercalate ((n.listeners.map (·.1)).qsort (· < ·)).toList

def main (args : List String) : IO UInt32 := do
  let steps := (args.head?.bind (·.toNat?)).getD 300
  let r ← run Roster.program
  let mut m := Roster.init
  let mut seed : UInt64 := 0x9E3779B97F4A7C15
  let mut sent : Std.HashMap String Nat := {}
  let mut maxNodes := 0
  for k in [0:steps] do
    let d ← r.dom.get
    let root ← r.root
    let dl := domLines d root
    let sl := semLines (Roster.view m)
    maxNodes := max maxNodes dl.length
    unless dl == sl do
      let i := (List.range (max dl.length sl.length)).find? (fun i => dl[i]? != sl[i]?) |>.getD 0
      IO.eprintln s!"step {k}: the semantics and the DOM model differ at node {i} ({dl.length} DOM nodes, {sl.length} in the semantics)\n dom: {dl[i]?}\n sem: {sl[i]?}"
      return 1
    -- a pseudo-random listener: mostly clicks, sometimes the liar switch
    seed := seed * 6364136223846793005 + 1442695040888963407
    let ev := if k % 9 == 4 then "change" else "click"
    let payload := if ev == "change" then (if k % 2 == 0 then "true" else "false") else ""
    let hs := d.preorderOf root
    let cands := (List.range hs.size).filter fun i => (d.get hs[i]!).listeners.any (·.1 == ev)
    if cands.isEmpty then continue
    let j := cands[(seed >>> 33).toNat % cands.length]!
    let some e := (nodes (Roster.view m))[j]?
      | do IO.eprintln s!"step {k}: no node {j} in the semantics"; return 1
    let some h := on? ev e
      | do IO.eprintln s!"step {k}: the DOM has a {ev} listener on node {j}, the semantics none"; return 1
    match h.decode payload with
    | some msg =>
      let name := match msg with
        | .toggle .. => "toggle" | .more _ => "more" | .fewer _ => "fewer" | .preset _ => "preset" | .random => "random"
        | .liar _ => "liar" | .ask => "ask" | .notarize => "notarize" | .notarized .. => "notarized"
      sent := sent.insert name (sent.getD name 0 + 1)
      r.fire hs[j]! ev payload
      m := Roster.Proofs.step msg m
    | none => r.fire hs[j]! ev payload
  let d ← r.dom.get
  unless d.errors.isEmpty do
    IO.eprintln s!"protocol errors: {d.errors}"
    return 1
  IO.println s!"semantics = DOM model on {steps} states (up to {maxNodes} nodes); messages sent: {sent.toList}"
  return 0
