import LeanUI
import LeanUI.Testing.Harness
import TodoMVC
open LeanUI LeanUI.Testing

/-! Judge probe: does the stale-slot misroute (an event built from the slot the page showed before an
earlier update was applied, as RemoteTransport.event does) reach the REAL TodoMVC example?
Scenario: filter "Active", two active todos, the user double-clicks the first todo's checkbox. -/

def withClass (d : Dom) (root : UInt32) (c : String) : Array UInt32 :=
  (d.reachable root).filter fun h => ((d.get h).attrs.find? (·.1 == "class")).any fun (_, v) => (v.splitOn " ").contains c

def slotOn (d : Dom) (h : UInt32) (ev : String) : Option UInt32 :=
  (d.get h).listeners.find? (·.1 == ev) |>.map (·.2.1)

/-- Every (node, event) that currently owns listener slot `s`. -/
def ownersOf (d : Dom) (root : UInt32) (s : UInt32) : Array String :=
  (d.reachable root).foldl (init := #[]) fun acc h =>
    (d.get h).listeners.foldl (init := acc) fun acc (ev, slot, _, _) =>
      if slot == s then acc.push s!"{ev} on <{(d.get h).tag} class={((d.get h).attrs.find? (·.1 == "class")).map (·.2)}>" else acc

partial def textIn (d : Dom) (h : UInt32) : String :=
  let n := d.get h
  if n.isText then n.text else String.join (n.kids.toList.map (textIn d))

def titles (r : Running) : IO (List String) := do
  let d ← r.dom.get
  return (withClass d (← r.root) "view").toList.map (textIn d)

def scenario (name : String) (url : String) (act : Running → IO (UInt32 × String × String)) : IO Unit := do
  IO.println s!"== {name}"
  -- the page as a synchronous (in-page wasm) user would see it: second event uses the slot the page shows THEN
  let r ← run TodoMVC.program url
  let d ← r.dom.get
  -- answer the storageGet so the app starts empty
  let some e := d.effects.reverse.find? (·.startsWith "storageGet cb=") | throw (IO.userError "no storageGet")
  let cb := ((e.drop "storageGet cb=".length).takeWhile Char.isDigit).toString.toNat!.toUInt32
  r.inst.callback cb false ""
  let add (s : String) : IO Unit := do
    let d ← r.dom.get
    let nt := (withClass d (← r.root) "new-todo")[0]!
    r.fire nt "input" s
    r.fire nt "keydown" "Enter"
  add "A"; add "B"
  IO.println s!"  rows on screen before: {← titles r}"
  let (slot, payload1, payload2) ← act r
  IO.println s!"  the page shows slot {slot} for the element under the cursor"
  r.inst.event slot payload1
  let d ← r.dom.get
  IO.println s!"  after event 1 the rows are {← titles r}; slot {slot} now belongs to: {ownersOf d (← r.root) slot}"
  r.inst.event slot payload2      -- built before update 1 reached the page, delivered after it
  IO.println s!"  after the stale event 2 the rows are {← titles r}"
  let d ← r.dom.get
  let stored := d.effects.reverse.find? (·.startsWith s!"storageSet {TodoMVC.storageKey}=")
  IO.println s!"  last stored list: {stored.map (·.drop s!"storageSet {TodoMVC.storageKey}=".length)}"

def main : IO Unit := do
  -- 1. Active filter, double click on A's checkbox (change events: checked=true, then checked=false)
  scenario "Active filter, double-click the first todo's checkbox" "/index.html#/active" fun r => do
    let d ← r.dom.get
    let tg := (withClass d (← r.root) "toggle")[0]!
    let some s := slotOn d tg "change" | throw (IO.userError "no change listener")
    return (s, "true", "false")
  -- 2. All filter, double click on A's destroy button
  scenario "All filter, double-click the first todo's destroy button" "/index.html#/" fun r => do
    let d ← r.dom.get
    let b := (withClass d (← r.root) "destroy")[0]!
    let some s := slotOn d b "click" | throw (IO.userError "no click listener")
    return (s, "", "")
  -- 3. Active filter, double click on "toggle all"
  scenario "Active filter, double-click toggle-all" "/index.html#/active" fun r => do
    let d ← r.dom.get
    let tg := (withClass d (← r.root) "toggle-all")[0]!
    let some s := slotOn d tg "change" | throw (IO.userError "no change listener")
    return (s, "true", "false")
