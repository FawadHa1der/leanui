import LeanUI.Testing.Harness
import TodoMVC
import Notes
import Counter
import Site
/-!
Probe: audit a real LeanUI program by random walks over its own listeners in the pure DOM model.
After every event: protocol errors, leaked handles, duplicate ids, `label for` without a target,
controls without an accessible name, images without alt. A failing walk is shrunk by dropping events.
-/
open LeanUI LeanUI.Testing

structure Ev where
  /-- index among the reachable (node, listener) pairs at that moment, modulo their count -/
  pick : Nat
  payload : Nat
  deriving Repr, Inhabited

def texts : Array String := #["", "a", "buy milk", "  ", "x y", "<b>", "é"]
def keys : Array String := #["Enter", "Escape", "a", "Tab"]

def payloadOf (event : String) (n : Nat) : String :=
  if event == "keydown" || event == "keyup" then keys[n % keys.size]!
  else if event == "change" then (if n % 3 == 0 then "true" else if n % 3 == 1 then "false" else texts[n % texts.size]!)
  else if event == "input" then texts[n % texts.size]!
  else if event == "submit" then s!"text={texts[n % texts.size]!}"
  else ""

partial def textOf (d : Dom) (h : UInt32) : String :=
  let n := d.get h
  if n.isText then n.text else n.kids.foldl (fun s k => s ++ textOf d k) ""

def attr? (n : DNode) (k : String) : Option String := (n.attrs.find? (·.1 == k)).map (·.2)

/-- The invariants checked in every state. -/
def violations (d : Dom) (root : UInt32) : Array String := Id.run do
  let mut out := d.errors.map (s!"protocol: {·}")
  let all := d.reachable root
  if all.size != d.nodes.size then out := out.push s!"{d.nodes.size - all.size} leaked handles"
  let mut ids : Array String := #[]
  for h in all do
    let n := d.get h
    if n.isText then continue
    if let some i := attr? n "id" then
      if ids.contains i then out := out.push s!"duplicate id {i.quote}" else ids := ids.push i
  for h in all do
    let n := d.get h
    if n.isText then continue
    if n.tag == "label" then
      if let some f := attr? n "for" then
        unless ids.contains f do out := out.push s!"<label for={f.quote}> has no target"
    if n.tag == "button" || (n.tag == "a" && (attr? n "href").isSome) then
      if (textOf d h).trimAscii.isEmpty && (attr? n "aria-label").isNone && (attr? n "title").isNone then
        out := out.push s!"<{n.tag} class={((attr? n "class").getD "").quote}> has no accessible name"
    if n.tag == "img" && (attr? n "alt").isNone then out := out.push "<img> without alt"
    if n.tag == "input" && (attr? n "type") != some "hidden" then
      let labelled := (attr? n "aria-label").isSome || (attr? n "placeholder").isSome || (attr? n "title").isSome ||
        ((attr? n "id").any fun i => all.any fun l => (d.get l).tag == "label" && attr? (d.get l) "for" == some i)
      -- a label that wraps the input also names it
      let wrapped := Id.run do
        let mut p := n.parent
        let mut fuel := 50
        while fuel > 0 do
          match p with
          | some q => if (d.get q).tag == "label" then return true else p := (d.get q).parent; fuel := fuel - 1
          | none => return false
        return false
      unless labelled || wrapped do out := out.push s!"<input class={((attr? n "class").getD "").quote}> has no label"
  return out

/-- Run a whole walk; every distinct violation with the step it first appeared at, and the states visited. -/
def walk {Model Msg : Type} (p : Program Model Msg) (flags : String) (evs : Array Ev) : IO (Array (Nat × String) × Nat) := do
  let r ← run p flags
  let mut i := 0
  let mut found : Array (Nat × String) := #[]
  let check : IO (Array String) := do let d ← r.dom.get; return violations d (← r.root)
  for msg in ← check do found := found.push (0, msg)
  for e in evs do
    let d ← r.dom.get
    let all := d.reachable (← r.root)
    let targets := all.foldl (init := #[]) fun acc h => (d.get h).listeners.foldl (fun acc (ev, slot, _, _) => acc.push (ev, slot)) acc
    if targets.isEmpty then break
    i := i + 1
    let (ev, slot) := targets[e.pick % targets.size]!
    r.inst.event slot (payloadOf ev e.payload)
    for msg in ← check do
      unless found.any (·.2 == msg) do found := found.push (i, msg)
  return (found, i)

def genWalk (seed len : Nat) : Array Ev := Id.run do
  let mut s := seed * 2654435761 + 12345
  let mut out := #[]
  for _ in [0:len] do
    s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    let a := s / 4294967296
    s := (s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
    out := out.push { pick := a % 1000003, payload := (s / 4294967296) % 1000 }
  return out

/-- Drop events while the walk still fails with a violation of the same kind. -/
partial def shrink {Model Msg : Type} (p : Program Model Msg) (flags : String) (evs : Array Ev) (kind : String) : IO (Array Ev) := do
  let mut cur := evs
  let mut changed := true
  while changed do
    changed := false
    let mut i := 0
    while i < cur.size do
      let cand := cur.eraseIdx! i
      if (← walk p flags cand).1.any (·.2.startsWith kind) then cur := cand; changed := true else i := i + 1
  return cur

def audit {Model Msg : Type} (name : String) (p : Program Model Msg) (flags : String) (walks len : Nat) : IO Unit := do
  let t ← IO.monoMsNow
  let mut states := 0
  let mut found : Array (String × Nat × Array Ev) := #[]   -- violation kind, step, walk prefix
  for seed in [0:walks] do
    let evs := genWalk seed len
    let (res, n) ← walk p flags evs
    states := states + n
    for (step, msg) in res do
      unless found.any (·.1 == msg) do found := found.push (msg, step, evs.extract 0 step)
  let dt := (← IO.monoMsNow) - t
  IO.println s!"{name}: {walks} walks × {len} events = {states} states in {dt} ms ({if dt == 0 then 0 else states * 1000 / dt} states/s), {found.size} distinct violations"
  for (msg, step, evs) in found do
    let small ← shrink p flags evs msg
    IO.println s!"  {msg}   (first seen at step {step}; shrunk to {small.size} events)"

def main : IO Unit := do
  audit "Counter" Counter.program "" 200 200
  audit "Notes" Notes.program "" 200 200
  audit "TodoMVC" TodoMVC.program "" 500 200
  audit "Site /" Site.program "/" 200 200
  audit "Site /examples" Site.program "/examples" 200 200
