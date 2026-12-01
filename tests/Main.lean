import LeanUI
import LeanUI.Testing.Harness
import LeanUI.Testing.Wire
import Std.Data.HashSet
open LeanUI LeanUI.Testing Attr

/-! A deterministic PRNG for randomised tests. -/
structure Rng where
  s : UInt64
def Rng.next (r : Rng) : Rng × Nat := let s := r.s * 6364136223846793005 + 1442695040888963407; (⟨s⟩, (s >>> 33).toNat)
def Rng.below (r : Rng) (n : Nat) : Rng × Nat := let (r, x) := r.next; (r, if n == 0 then 0 else x % n)

def shuffle (r : Rng) (xs : Array Nat) : Rng × Array Nat := Id.run do
  let mut r := r; let mut a := xs
  for i in [0:a.size] do
    let (r', j) := r.below (a.size - i); r := r'
    a := a.swapIfInBounds i (i + j)
  return (r, a)

/-! ## A counter -/
inductive CMsg | inc | dec | set (n : Nat)
def counter : Program Nat CMsg where
  init _ := (0, .none)
  update m n := match m with | .inc => (n + 1, .none) | .dec => (n - 1, .none) | .set k => (k, .none)
  view n := el "div" #[cls "counter"] #[
    el "button" #[id "dec", onClick .dec] #[text "-"],
    el "span" #[id "value"] #[text (toString n)],
    el "button" #[id "inc", onClick .inc] #[text "+"],
    el "input" #[id "box", value (toString n), onInput fun s => .set (s.toNat?.getD 0)] #[]]

def testCounter : IO Unit := do
  let r ← run counter
  r.check (counter.view 0) "counter mount"
  for _ in [0:3] do r.click "id" "inc"
  r.check (counter.view 3) "counter after 3 inc"
  r.fire (← r.find "id" "box") "input" "41"
  r.check (counter.view 41) "counter after input"
  r.click "id" "dec"
  r.check (counter.view 40) "counter after dec"
  IO.println "  counter: ok"

/-! ## Keyed and positional lists under random edits -/
inductive LMsg | setRows (rows : Array Nat) | pick (k : Nat)
structure LModel where
  rows : Array Nat := #[]
  picked : Option Nat := none
/-- How the test list renders its rows. `keyedLazyNoId` leaves the row's id out of the lazy deps,
the idiom Bench and TodoMVC use: the rows are then told apart by their keys alone, so the list is
correct only if the diff compares a lazy node's key like a dependency. -/
inductive ListMode | positional | keyed | keyedLazy | keyedLazyNoId
  deriving BEq

def ListMode.name : ListMode → String
  | .positional => "positional" | .keyed => "keyed" | .keyedLazy => "keyed lazy"
  | .keyedLazyNoId => "keyed lazy (key not in deps)"

def rowView (keyed : Bool) (picked : Bool) (k : Nat) : Html LMsg :=
  el "li" ((if keyed then #[Attr.key (toString k)] else #[]) ++
    #[cls (if picked then "picked" else "row"), onClick (.pick k)])
    #[text s!"row {k}", el "b" #[] #[text (toString (k * 7 % 13))]]

def listView (mode : ListMode) (m : LModel) : Html LMsg :=
  el "ul" #[id "list"] (m.rows.map fun k =>
    let picked := m.picked == some k
    match mode with
    | .positional => rowView false picked k
    | .keyed => rowView true picked k
    | .keyedLazy => keyed (toString k) (lazy (k, picked) fun _ => rowView false picked k)
    | .keyedLazyNoId => keyedLazy (toString k) picked fun _ => rowView false picked k)
def listProg (mode : ListMode) : Program LModel LMsg where
  init _ := ({}, .none)
  update m s := match m with | .setRows rs => ({ s with rows := rs }, .none) | .pick k => ({ s with picked := some k }, .none)
  view := listView mode

def decodeRows (s : String) : Option LMsg :=
  some (.setRows ((s.splitOn ",").filterMap String.toNat? |>.toArray))

/-- Drive a list through random edits. A hidden control button carries the next row list in its
event payload, so every edit goes through the same event path the browser uses. -/
def testLists (mode : ListMode) (iters : Nat) : IO Unit := do
  let mut rng : Rng := ⟨match mode with | .keyed => 7 | .keyedLazy => 3 | .keyedLazyNoId => 5 | .positional => 11⟩
  let p : Program LModel LMsg := { listProg mode with
    view := fun m => el "div" #[] #[
      el "button" #[id "go", Attr.on "click" { payload := .value, decode := decodeRows }] #[],
      listView mode m] }
  let r ← run p
  let mut model : LModel := {}
  let mut pool : Array Nat := #[]
  for it in [0:iters] do
    -- random edit: shuffle, insert, delete, replace, sometimes clear or reverse
    let (rng', op) := rng.below 7; rng := rng'
    let mut rows := model.rows
    if op == 0 then let (rng', s) := shuffle rng rows; rng := rng'; rows := s
    else if op == 1 then
      let (rng', n) := rng.below 6; rng := rng'
      for _ in [0:n + 1] do pool := pool.push (1000 + pool.size); rows := rows.insertIdxIfInBounds (pool.size % (rows.size + 1)) pool.back!
    else if op == 2 then
      let (rng', n) := rng.below 4; rng := rng'
      for _ in [0:n + 1] do if rows.size > 0 then rows := rows.eraseIdxIfInBounds (pool.size % rows.size)
    else if op == 3 then rows := rows.reverse
    else if op == 4 then
      let (rng', n) := rng.below 30; rng := rng'; rows := (Array.range n).map (· + 5000 + it * 100)
    else if op == 5 then
      if rows.size > 3 then let a := rows[1]!; rows := (rows.set! 1 rows[rows.size - 2]!).set! (rows.size - 2) a
    else rows := #[]
    model := { model with rows }
    r.fire (← r.find "id" "go") "click" (",".intercalate (rows.toList.map toString))
    r.check (p.view model) s!"{mode.name} iteration {it}"
    -- click a row to exercise slot routing after reorders
    if rows.size > 0 && it % 3 == 0 then
      let k := rows[it % rows.size]!
      let d ← r.dom.get
      let li := d.reachable (← r.root) |>.find? fun h => (d.get h).tag == "li" && (d.get (d.get h).kids[0]!).text == s!"row {k}"
      match li with
      | some h => r.fire h "click"; model := { model with picked := some k }; r.check (p.view model) s!"pick {k} at {it}"
      | none => throw (IO.userError s!"row {k} not found")
  IO.println s!"  {mode.name} lists, {iters} random edits: ok"

/-! ## A lazy node's key is compared like a dependency

`keyedLazy k deps render` rows whose deps are all equal (here `()`) differ only by key. Both
places where the diff skips a lazy node must compare the key: `sameF` (the unchanged-subtree check,
which pairs children by position in a small subtree) and `patchNode` (reached for lists diffed by
position, e.g. with a duplicate key). Each step below fails if one of them compares deps only. -/
def keyContractView (rows : Array Nat) : Html LMsg :=
  el "div" #[] #[
    el "button" #[id "go", Attr.on "click" { payload := .value, decode := decodeRows }] #[],
    el "ul" #[id "list"] (rows.map fun k => keyedLazy (toString k) () fun _ => el "li" #[] #[text s!"row {k}"])]

def testKeyContract : IO Unit := do
  let p : Program LModel LMsg := { listProg .keyedLazyNoId with view := fun m => keyContractView m.rows }
  let r ← run p
  r.check (keyContractView #[]) "key contract: mount"
  -- [1,2,3] then reversed: a small subtree, so `sameF` pairs the rows by position;
  -- then lists with a duplicate key, diffed by position through `patchNode`
  for rows in [#[1, 2, 3], #[3, 2, 1], #[1, 1, 2], #[2, 1, 1], #[1, 2, 1]] do
    r.fire (← r.find "id" "go") "click" (",".intercalate (rows.toList.map toString))
    r.check (keyContractView rows) s!"key contract: rows {rows} with equal deps"
  IO.println "  keyed lazy rows with equal deps (key compared like a dependency): ok"

/-! ## Childless elements share one empty array

Mounting a childless element (or one without listeners) must not allocate an empty array for it:
a `#[]` written in an argument position is allocated every time it runs, and 1,000 benchmark rows
would keep 2,000 such arrays alive. Checked by address, on rows mounted at startup and on rows
created by an update (the patch path). -/
private unsafe def addrImpl {α : Type} (a : α) : USize := ptrAddrUnsafe a
@[implemented_by addrImpl] opaque addrOf {α : Type} (a : α) : USize

/-- The distinct addresses of the empty children arrays and the empty listener tables. -/
partial def emptyArrays (n : Node Unit) (acc : Std.HashSet USize × Std.HashSet USize := ({}, {})) :
    Std.HashSet USize × Std.HashSet USize :=
  match n with
  | .elem _ _ _ _ _ ls kids _ =>
    let acc := if kids.isEmpty then (acc.1.insert (addrOf kids), acc.2) else acc
    let acc := if ls.isEmpty then (acc.1, acc.2.insert (addrOf ls)) else acc
    kids.foldl (fun acc k => emptyArrays k acc) acc
  | .lazy _ _ n => emptyArrays n acc
  | .text .. => acc

/-- A benchmark-like row: two childless elements (the span and the last cell), one listener. -/
def emptyRow (i : Nat) : Html Unit :=
  el "tr" #[] #[el "td" #[cls "col-md-1"] #[text (toString i)],
    el "td" #[] #[el "a" #[onClick ()] #[text "label"]],
    el "td" #[] #[el "a" #[] #[el "span" #[cls "remove"] #[]]], el "td" #[] #[]]

def testSharedEmpty : IO Unit := do
  let p : Program Nat Unit := {
    init := fun _ => (1000, .none), update := fun _ n => (n + 1000, .none)
    view := fun n => el "tbody" #[] ((Array.range n).map emptyRow) }
  let st := initState p "" "#app" false
  let st := ((stepMsgs p #[()]).run st).2
  let (kids, ls) := emptyArrays st.tree
  unless kids.size == 1 && ls.size == 1 do
    throw (IO.userError s!"2,000 rows hold {kids.size} distinct empty children arrays and {ls.size} distinct empty listener tables (want 1 each)")
  IO.println "  childless elements share one empty array: ok"

/-! ## What a `DiffM` loop allocates

The convention in `LeanUI/Diff.lean` ("State passing") rests on how Lean compiles `StateM`: a call
that is not inlined returns its result and the state as a fresh pair, while a loop costs nothing
per iteration by itself. This pins both, so a toolchain that changes either fails here. -/

/-- Small objects allocated while `f ()` is evaluated (`IO.getNumHeartbeats` counts them). -/
@[noinline] def smallObjectsIn (f : Unit → α) : IO Nat := do
  let h0 ← IO.getNumHeartbeats
  let _ ← IO.lazyPure f
  let h1 ← IO.getNumHeartbeats
  return h1 - h0

def loopForInline (xs : Array Nat) : DiffM Unit Unit := do
  for x in xs do modify fun s => { s with nextNode := s.nextNode + x.toUInt32 }

def loopWhileInline (n : Nat) : DiffM Unit Unit := do
  let mut i := 0
  while i < n do
    modify fun s => { s with nextNode := s.nextNode + 1 }
    i := i + 1

@[noinline] def bumpNextNode (x : Nat) : DiffM Unit Unit :=
  modify fun s => { s with nextNode := s.nextNode + x.toUInt32 }

def loopForCalling (xs : Array Nat) : DiffM Unit Unit := do
  for x in xs do bumpNextNode x

def loopWhileCalling (n : Nat) : DiffM Unit Unit := do
  let mut i := 0
  while i < n do
    bumpNextNode i
    i := i + 1

def testLoopPairs : IO Unit := do
  -- a fresh, uniquely owned state per measurement (`seed` is a run-time value, so the compiler
  -- cannot make the state a shared constant)
  let seed := (← IO.monoNanosNow) % 1
  let cost (run : Nat → DiffM Unit Unit) (n : Nat) : IO Nat := do
    let s : DiffState Unit ← IO.lazyPure fun _ => { nextNode := 1 + seed.toUInt32 }
    smallObjectsIn fun _ => ((run n).run s).2.nextNode
  let perIter (name : String) (run : Nat → DiffM Unit Unit) (want : Nat) : IO Unit := do
    let c0 ← cost run 0
    let c1 ← cost run 1000
    unless c1 == c0 + 1000 * want do
      throw (IO.userError s!"{name}: {c0} small objects for 0 iterations, {c1} for 1,000 (want {want} more per iteration)")
  perIter "for, inline update" (fun n => loopForInline (Array.range n)) 0
  perIter "while, inline update" loopWhileInline 0
  perIter "for, non-inlined call" (fun n => loopForCalling (Array.range n)) 1
  perIter "while, non-inlined call" loopWhileCalling 1
  IO.println "  DiffM loops allocate only through non-inlined calls (one pair each): ok"

/-! ## The planner's list model -/
def testPlanner (iters : Nat) : IO Unit := do
  let mut rng : Rng := ⟨42⟩
  for it in [0:iters] do
    let (rng', n) := rng.below 12; rng := rng'
    let (rng', m) := rng.below 12; rng := rng'
    let (rng', a) := shuffle rng ((Array.range n).map (· * 2)); rng := rng'
    let (rng', b) := shuffle rng ((Array.range m).map (· + 3)); rng := rng'
    let old := a.map toString; let new := b.map toString
    let p := Keyed.plan old new
    let got := Keyed.applyList old new p
    unless got == new.toList do throw (IO.userError s!"plan wrong at {it}: {old} -> {new}: {got}")
    -- minimality sanity: stable nodes never exceed reused ones
    unless (p.move.filter (!·)).size ≤ (p.src.filter Option.isSome).size do throw (IO.userError "stable > reused")
  IO.println s!"  planner list model, {iters} random pairs: ok"

/-! ## Lazy subtrees are skipped -/
def testLazy : IO Unit := do
  let calls ← IO.mkRef 0
  let _ := calls
  let p : Program Nat Unit := {
    init := fun _ => (0, .none), update := fun _ n => (n + 1, .none)
    view := fun n => el "div" #[] #[
      el "button" #[id "b", onClick ()] #[text (toString n)],
      lazy 7 fun _ => el "p" #[] #[text "static"]] }
  let r ← run p
  r.click "id" "b"; r.click "id" "b"
  r.check (p.view 2) "lazy"
  IO.println "  lazy: ok"

def testRender : IO Unit := do
  let v : Html Unit := el "p" #[cls "a\"b"] #[text "x<y", text "", text "z", el "input" #[value "v"] #[]]
  let got := v.render
  let want := "<p class=\"a&quot;b\">x&lt;y<!--|--><!--t--><!--|-->z<input value=\"v\"></p>"
  unless got == want do throw (IO.userError s!"render: {got}")
  IO.println "  render: ok"

/-- `Html.render` writes a tag or attribute name only if the HTML tokenizer reads it back as one
name, with ASCII upper case lowered (LeanUI/Render.lean): the exact output for names it must
refuse and for unusual names it must write as they are. -/
def testRenderNames : IO Unit := do
  let mut checks := 0
  let same (v : Html Unit) (want what : String) : IO Unit :=
    unless v.render == want do
      throw (IO.userError s!"render names, {what}: {v.render.quote}, expected {want.quote}")
  -- A refused name as an attribute and as a property of each of the three forms, each on an
  -- element of its own: a property is also left out when an attribute of its name exists, so
  -- beside such an attribute this would not notice a property whose name is not checked.
  let refused (name : String) : IO Unit := do
    same (el "p" #[.attr name "v"] #[]) "<p></p>" s!"attribute {name.quote}"
    same (el "p" #[.prop name (.str "v")] #[]) "<p></p>" s!"string property {name.quote}"
    same (el "p" #[.prop name (.bool true)] #[]) "<p></p>" s!"boolean property {name.quote}"
    same (el "p" #[.prop name (.num 2)] #[]) "<p></p>" s!"number property {name.quote}"
  -- an attribute or property with a refused name is not written (properties render three ways)
  let markup := "a><img src=x onerror=window.__pwned=1 b"
  same (el "div" #[.attr markup "v"] #[text "hi"]) "<div>hi</div>" "attribute"
  same (el "input" #[.prop markup (.str "v")] #[]) "<input>" "string property"
  same (el "input" #[.prop markup (.bool true)] #[]) "<input>" "boolean property"
  same (el "input" #[.prop markup (.num 2)] #[]) "<input>" "number property"
  -- an element with a refused tag name is `x-invalid`, with its attributes and children
  same (el "img src=x onerror=window.__pwned=2" #[cls "c"] #[text "hi"]) "<x-invalid class=\"c\">hi</x-invalid>" "tag"
  same (el "a b" #[.attr "c d" "v", id "i"] #[el "e/f" #[.attr "g>h" "v"] #[text "t"], text "u"])
    "<x-invalid id=\"i\"><x-invalid>t</x-invalid>u</x-invalid>" "nested"
  -- the empty name
  same (el "" #[.attr "" "v", id "i"] #[]) "<x-invalid id=\"i\"></x-invalid>" "empty names"
  refused ""
  checks := checks + 11
  -- each refused character: at the start, in the middle and at the end of a name, right after a
  -- non-ASCII letter, and 60 bytes into a name
  let long := "".pushn 'a' 60
  for c in ['\t', '\n', '\x0c', '\r', ' ', '/', '>', '\x00'] do
    for name in [s!"{c}a", s!"a{c}b", s!"a{c}", s!"aé{c}b", s!"{long}{c}b"] do
      same (el name #[] #[]) "<x-invalid></x-invalid>" s!"tag {name.quote}"
      checks := checks + 1
  for c in ['\t', '\n', '\x0c', '\r', ' ', '/', '>', '=', '\x00', '"', '\'', '<'] do
    for name in [s!"{c}", s!"{c}a", s!"a{c}b", s!"a{c}", s!"é{c}b", s!"{long}{c}b"] do
      refused name
      checks := checks + 4
  -- a tag name starts with an ASCII letter (`@`, `[`, the backtick and `{` are the characters next
  -- to `A`, `Z`, `a` and `z`)
  for name in ["1a", "-a", "_a", ":a", "é", "!--", "?a", "/a", "@a", "[a", "`a", "{a", "\u0120"] do
    same (el name #[] #[]) "<x-invalid></x-invalid>" s!"tag {name.quote}"
    checks := checks + 1
  -- valid names are written as they are, however unusual: upper case, a custom element, a
  -- non-ASCII letter after the first character, a long name
  same (el "my-el" #[.attr "data-x" "1", .attr "aria-label" "l", .attr "xlink:href" "#a", .attr "viewBox" "0 0 1 1"] #[])
    "<my-el data-x=\"1\" aria-label=\"l\" xlink:href=\"#a\" viewBox=\"0 0 1 1\"></my-el>" "unusual attributes"
  same (el "DIV" #[.attr "ID" "i", .prop "tabIndex" (.num 2), .prop "é" (.bool true)] #[el "my-élément" #[] #[], el "h1" #[] #[]])
    "<DIV ID=\"i\" tabIndex=\"2.000000\" é><my-élément></my-élément><h1></h1></DIV>" "upper case and non-ASCII"
  same (el s!"x-{long}" #[.attr s!"data-{long}" "v", .prop s!"é{long}" (.bool true)] #[])
    s!"<x-{long} data-{long}=\"v\" é{long}></x-{long}>" "long names"
  -- `=`, `"`, `'` and `<` are refused in attribute names only
  same (el "a=b\"c'd<e" #[] #[]) "<a=b\"c'd<e></a=b\"c'd<e>" "a tag name with =, quotes and <"
  -- letters whose code points end in the byte of a refused character (U+0120 in 0x20, U+013E in
  -- `>`, U+022F in `/`, U+0100 in NUL, U+013D in `=`, U+0122 in `"`): the check reads UTF-8 bytes
  let low := "\u0120\u013e\u022f\u0100\u013d\u0122"
  same (el ("a" ++ low) #[.attr low "v"] #[]) s!"<a{low} {low}=\"v\"></a{low}>" "letters ending in a refused byte"
  -- a refused name does not hide a valid one, a void element stays void, and the line feed
  -- that `pre` doubles is not doubled in `x-invalid`
  same (el "br" #[.attr "a b" "1", cls "c", .attr "a b" "2"] #[]) "<br class=\"c\">" "void"
  same (el "pre " #[] #[text "\nx"]) "<x-invalid>\nx</x-invalid>" "not pre"
  checks := checks + 7
  IO.println s!"  render, names ({checks} exact outputs): ok"

/-! ## Subscriptions shared by several parts of an app -/
inductive SMsg | urlA (u : String) | urlB (u : String) | tickA | tickB
def subsProg : Program (Array String) SMsg where
  init _ := (#[], .none)
  update m log := (log.push (match m with
    | .urlA u => s!"A {u}" | .urlB u => s!"B {u}" | .tickA => "tickA" | .tickB => "tickB"), .none)
  view log := el "ul" #[] (log.map fun s => el "li" #[] #[text s])
  -- two components that both follow the URL and both tick every second
  subscriptions _ := .batch #[(Sub.urlChanges SMsg.urlA), .every 1000 .tickA,
    (Sub.batch #[.urlChanges .urlB, .every 1000 .tickB])]

def testSharedSubs : IO Unit := do
  let r ← run subsProg
  let d ← r.dom.get
  let cbOf (pfx : String) : IO UInt32 := do
    let ws := d.effects.filter (·.startsWith pfx)
    unless ws.size == 1 do throw (IO.userError s!"expected one {pfx} subscription, got {ws}")
    return (((ws[0]!.drop pfx.length).takeWhile Char.isDigit).toString.toNat!).toUInt32
  let url ← cbOf s!"op{Op.urlListen} "
  let tick ← cbOf "interval "
  r.inst.callback url true "/x"
  r.inst.callback tick true ""
  r.check (subsProg.view #["A /x", "B /x", "tickA", "tickB"]) "shared subscriptions"
  IO.println "  shared subscriptions: ok"

def testVoid : IO Unit := do
  for t in voidElements ++ ["div", "td", "tr", "a", "p", "span", "section", "textarea", "inputs", "b", ""] do
    unless isVoid t == voidElements.contains t do throw (IO.userError s!"isVoid {t}")
  IO.println "  void elements: ok"

/-! ## Encoding primitives (`pushU32`, `appendUtf8` and interning; compiled as inline C) -/

/-- The specification of `pushU32`, compiled as ordinary Lean (byte pushes). -/
def refPushU32 (b : ByteArray) (x : UInt32) : ByteArray :=
  b |>.push x.toUInt8 |>.push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 24).toUInt8

def encStrs : Array String := #["", "a", "col-md-1", "é", "😀 x", "naïve \x00 nul",
  String.ofList (List.replicate 70000 'z'), "remove glyphicon glyphicon-remove"]

/-- One random append (`k = 0`: a word, else a string), by the primitives or by the specification. -/
def encStep (spec : Bool) (a : ByteArray) (k x : Nat) : ByteArray :=
  if k == 0 then
    let w := (x * 2654435761 % 4294967296).toUInt32
    if spec then refPushU32 a w else pushU32 a w
  else
    let s := encStrs[x % encStrs.size]!
    if spec then a ++ s.toUTF8 else appendUtf8 a s

/-- Interning as `0a415c1` defined it (`get?`, then the caller writes its words): the reference
that the allocation-free `intern` and `named` must match exactly, from any starting counter. -/
def refIntern (b : Buf) (nm : String) : UInt32 × Buf :=
  match b.names.get? nm with
  | some n => (n, b)
  | none =>
    let n := b.nextName
    (n, ({ b with names := b.names.insert nm n, nextName := n + 1 }.w Op.intern |>.w n |>.s nm))

/-- One command that names something (`k` picks which), by the writers or by the reference. -/
def namedStep (spec : Bool) (b : Buf) (k : Nat) (node : UInt32) (nm v : String) : Buf :=
  if spec then
    let (n, b) := refIntern b nm
    match k with
    | 0 => b.w Op.createElement |>.w node |>.w Ns.svg.code |>.w n
    | 1 => b.w Op.setAttr |>.w node |>.w n |>.s v
    | 2 => b.w Op.removeAttr |>.w node |>.w n
    | 3 => b.w Op.setPropStr |>.w node |>.w n |>.s v
    | 4 => b.w Op.setPropBool |>.w node |>.w n |>.w 1
    | 5 => b.w Op.removeProp |>.w node |>.w n
    | 6 => b.w Op.setListener |>.w node |>.w n |>.w (node + 1) |>.w Payload.value.code |>.w 3
    | _ => b.w Op.removeListener |>.w node |>.w n
  else
    match k with
    | 0 => b.createElement node .svg nm
    | 1 => b.setAttr node nm v
    | 2 => b.removeAttr node nm
    | 3 => b.setProp node nm (.str v)
    | 4 => b.setProp node nm (.bool true)
    | 5 => b.removeProp node nm
    | 6 => b.setListener node nm (node + 1) .value 3
    | _ => b.removeListener node nm

def testEncoding : IO Unit := do
  let fail (what : String) : IO Unit := throw (IO.userError s!"encoding: {what}")
  -- random appends to arrays of every starting capacity; every 7th step appends to a shared array
  -- (the old one stays alive and must not change)
  let mut rng : Rng := ⟨7⟩
  for cap in [0, 1, 3, 4, 5, 8, 4096] do
    let mut a := ByteArray.emptyWithCapacity cap
    let mut ref := ByteArray.emptyWithCapacity cap
    for step in [0:400] do
      let (r1, k) := rng.below 3; let (r2, x) := r1.below 0x7fffffff; rng := r2
      if step % 7 == 0 then
        let keep := a
        let before := keep.toList
        a := encStep false a k x
        if keep.toList != before then fail s!"shared array changed (cap {cap}, step {step})"
      else
        a := encStep false a k x
      ref := encStep true ref k x
      if a != ref then fail s!"cap {cap}, step {step}: {a.size} bytes, want {ref.size}"
  -- interning: ids from 1 in order of first use, one INTERN each, `intern` agrees with the writers
  let b : Buf := {}
  let b := b.setAttr 1 "class" "x" |>.setAttr 2 "class" "y" |>.createElement 3 .html "td"
  let (cid, b) := b.intern "class"
  let (tid, b) := b.intern "td"
  let (nid, b) := b.intern "new"
  let (nid2, b) := b.intern "new"
  unless (cid, tid, nid, nid2, b.nextName, b.names.size) == (1, 2, 3, 3, 4, 3) do
    fail s!"intern ids {(cid, tid, nid, nid2, b.nextName, b.names.size)}"
  match Wire.decode b.ops b.strs with
  | .error e => fail s!"wire: {e}"
  | .ok cmds =>
    let interns := cmds.filterMap fun c => match c.op with | .intern i s => some (i, s) | _ => none
    unless interns == #[(1, "class"), (2, "td"), (3, "new")] do fail s!"INTERN commands {interns}"
  -- random sessions of `intern` and every named writer (and `reset`) against the reference, from
  -- several starting counters: 0 (a name can then have id 0, which `getD … 0` also returns for a
  -- miss) and the counter wrapping through 0 included
  let pool := #["a", "class", "td", "", "é", "😀", "click", "input", "a\x00b"] ++
    (Array.range 24).map (s!"n{·}")
  for start in [0, 1, 2, 1000, 0xFFFFFFF0, 0xFFFFFFFE, 0xFFFFFFFF] do
    let mut b : Buf := { nextName := start }
    let mut ref : Buf := { nextName := start }
    for step in [0:600] do
      let (r1, k) := rng.below 10; let (r2, i) := r1.below pool.size; let (r3, node) := r2.below 5000
      rng := r3
      let nm := pool[i]!
      if k == 8 then
        let (n, b') := b.intern nm
        let (rn, ref') := refIntern ref nm
        if n != rn then fail s!"intern {nm.quote} = {n}, want {rn} (start {start}, step {step})"
        b := b'; ref := ref'
      else if k == 9 then
        b := b.reset; ref := ref.reset
      else
        b := namedStep false b k node.toUInt32 nm s!"v{step}"
        ref := namedStep true ref k node.toUInt32 nm s!"v{step}"
      let same := b.ops == ref.ops && b.strs == ref.strs && b.units == ref.units &&
        b.nextName == ref.nextName && b.names.size == ref.names.size &&
        pool.all fun n => b.names.get? n == ref.names.get? n
      unless same do
        fail s!"named writers differ from the reference (start {start}, step {step}, op {k}, name {nm.quote})"
  IO.println "  encoding primitives: ok"

/-! ## The inline C against its specification, reference counts included

The first loop of `testEncoding` appends constant strings. A constant is a persistent object, whose
references the runtime does not count, so a wrong count in the C does not show there: with C that
released the string once too often (the earlier C, compiled by Lean 4.36.0), that loop passed. Most
runs then died in the named writers of `testEncoding`, whose strings are built at run time, with a
segmentation fault and no message; the others got through `testEncoding` and failed a later test
with a wrong DOM. Here every string and array is built at run time, and the checks read reference
counts as well as bytes: after a call the string has the references it had before, the result has
one, and a second holder of the array has the old bytes and the only reference to them. The inputs
are chosen for both ways through the C: its own stores, in place, into an exclusive array with
room; and the compiled Lean body (`pushU32Slow`, `appendUtf8Slow`) for an array that is full, held
twice, or shared between threads (counted atomically, never exclusive for the C).

What the test does not see:

* Which of the two wrote an exclusive array with room. The C's stores and the Lean body both write
  it in place, so C whose fast path is never taken passes. That is a slowdown, not a wrong result,
  and `leanui-perf` (`tests/Perf.lean`) is where it shows.
* The reference count of an exclusive array without room, in either direction. The array grows
  into a new one, and nobody is left who could look at the old one. C that kept a reference to it
  passes. C that released it once too often ends most runs with a segmentation fault and no
  message, and passes in the others. (A reference kept to an array that is written in place, has a
  second holder or is shared between threads does show in a count.)
* The counts of objects shared between threads while the threads run. `isExclusiveUnsafe` is false
  for every such object, so the threads part compares each result in bytes only, and reads the
  count of the shared array and of the shared string once, when the threads have ended
  (`countNow`): one reference to each must be left. -/

/-- The specification of `appendUtf8`, compiled as ordinary Lean. -/
def refAppendUtf8 (b : ByteArray) (s : String) : ByteArray := b ++ s.toUTF8

-- The two reference functions are the definitions the kernel sees (what the C does, the runs check)
example : @pushU32 = @refPushU32 := rfl
example : @appendUtf8 = @refAppendUtf8 := rfl

@[noinline] private unsafe def exclusiveImpl {α : Type} (a : @& α) : BaseIO Bool := pure (isExclusiveUnsafe a)
/-- Whether `a` has exactly one reference at this point of the run (read without taking one). -/
@[implemented_by exclusiveImpl] opaque exclusive {α : Type} (a : @& α) : BaseIO Bool

@[noinline] private unsafe def addrNowImpl {α : Type} (a : @& α) : BaseIO USize := pure (ptrAddrUnsafe a)
/-- The address of `a` at this point of the run (a pure `addrOf a` may be computed later, and the
reference it then needs would make the write under test copy). -/
@[implemented_by addrNowImpl] opaque addrNow {α : Type} (a : @& α) : BaseIO USize

/-- The reference-count field of the object `a` as the runtime stores it (`lean.h`): `n` references
are `n` for an object of one thread and `-n` for an object shared between threads, whose
references are counted atomically. Test only: it is how the count of an object of the second kind
can be read at all. -/
@[extern c inline "((uint32_t)((lean_object *)#2)->m_rc)"]
opaque countField {α : Type} (a : @& α) : Int32

/-- `countField a` at this point of the run. -/
@[noinline] def countNow {α : Type} (a : @& α) : BaseIO Int32 := pure (countField a)

/-- The capacity of the byte array `a` as the runtime stores it (`lean_sarray_capacity` in
`lean.h`). Test only: Lean has no function that returns it, and it is how bytes written past the
end of an array are seen (the array then holds more bytes than it has room for). -/
@[extern c inline "((size_t)lean_sarray_capacity(#1))"]
opaque capacityField (a : @& ByteArray) : USize

/-- `capacityField a` at this point of the run. -/
@[noinline] def capacityNow (a : @& ByteArray) : BaseIO USize := pure (capacityField a)

/-- Report a failed check and stop at once. An exception would first release what the failing
function holds, and after a wrong reference count that can crash before the message is out. -/
def failNow (what : String) : IO Unit := do
  IO.eprintln s!"inline C: {what}"
  IO.Process.exit 1

/-- Characters of one to four UTF-8 bytes, NUL among them. -/
def encChars : Array Char := #['a', 'Z', '0', ' ', '"', '\x00', 'é', 'ß', '→', '漢', '😀', '\n']

/-- A string of `n` characters built at run time: a new object with one reference, also when it
is empty (an action, so the compiler cannot make it a constant). -/
@[noinline] def heapStr (n seed : Nat) : BaseIO String :=
  pure (String.ofList ((List.range n).map fun i => encChars[(seed + i * 7) % encChars.size]!))

/-- A new array of `n` bytes with room for `room` more, with one reference. -/
@[noinline] def heapBuf (n room : Nat) : BaseIO ByteArray := do
  let mut a := ByteArray.emptyWithCapacity (n + room)
  for i in [0:n] do a := a.push (i * 37 + 11).toUInt8
  return a

/-- What to say when a result holds more bytes than its capacity: the C wrote past the end of an
array without room (its capacity test is missing or off by one). -/
def pastCapacity : String := "the result holds more bytes than its capacity (bytes were written past its end)"

/-- What to say when an exclusive array with room did not come back at its own address. Nothing is
asked of the address of an array without room. The runtime grows it into a new block, but that
block can be the one the array had: `pushU32Slow` grows an empty array without room twice (to 2
bytes, then to 6), the first step frees the old block, and the allocator may hand it out again for
the second (seen with Lean 4.34.0; not seen with 4.35.0 to 4.37.0-rc1). -/
def notInPlace : String := "an exclusive array with room was not written in place"

/-- One `pushU32` on an array of `n` bytes with room for `room` more, exclusive or `shared` (held a
second time): the bytes, and the reference counts afterwards. -/
def checkPush (n room : Nat) (shared : Bool) : IO Unit := do
  let fail (what : String) : IO Unit :=
    failNow s!"pushU32 on {n} bytes with room for {room}{if shared then " (held twice)" else ""}: {what}"
  let x : UInt32 := 0x80c0ffee + n.toUInt32
  let want := refPushU32 (← heapBuf n room) x
  let buf ← heapBuf n room
  let addr ← addrNow buf
  let kept := if shared then some buf else none
  unless (← exclusive buf) == !shared do fail "test setup: the array's reference count"
  let out := pushU32 buf x
  let outAddr ← addrNow out
  unless out == want do fail s!"{out.size} bytes that differ from the specification's {want.size}"
  unless (← exclusive out) do fail "the result is not exclusive"
  unless out.size ≤ (← capacityNow out).toNat do fail pastCapacity
  if !shared && room ≥ 4 && outAddr != addr then fail notInPlace
  if let some old := kept then
    -- `kept` is given up here, so `old` is the only reference unless the call kept the one it was given
    unless old == (← heapBuf n room) do fail "the bytes of the array's other holder changed"
    unless (← exclusive old) do fail "the reference given to the call was not released"

/-- One `appendUtf8` of a string of `k` characters, held once or `twice`, to such an array. -/
def checkAppend (n room k : Nat) (shared twice : Bool) : IO Unit := do
  let fail (what : String) : IO Unit :=
    failNow (s!"appendUtf8 of a {k}-character string{if twice then " (held twice)" else ""} to {n} bytes " ++
      s!"with room for {room}{if shared then " (held twice)" else ""}: {what}")
  let s ← heapStr k (n + room)
  let want := refAppendUtf8 (← heapBuf n room) s
  let buf ← heapBuf n room
  let addr ← addrNow buf
  let kept := if shared then some buf else none
  let twin := if twice then some s else none
  unless (← exclusive buf) == !shared && (← exclusive s) == !twice do fail "test setup: a reference count"
  let out := appendUtf8 buf s
  let outAddr ← addrNow out
  unless out == want do fail s!"{out.size} bytes that differ from the specification's {want.size}"
  unless (← exclusive out) do fail "the result is not exclusive"
  unless out.size ≤ (← capacityNow out).toNat do fail pastCapacity
  if !shared && room ≥ s.utf8ByteSize && outAddr != addr then fail notInPlace
  if let some old := kept then
    unless old == (← heapBuf n room) do fail "the bytes of the array's other holder changed"
    unless (← exclusive old) do fail "the reference given to the call was not released"
  -- the call borrows the string: it has the references it had (with two holders, a release too
  -- many shows here without the string being freed), and one once its second holder lets go
  unless (← exclusive s) == !twice do
    fail (if twice then "the string lost a reference: two are held" else "the string's reference count changed")
  if let some t := twin then
    unless t == s do fail "the string's second holder has another string"
  unless (← exclusive s) do fail "a reference to the string was kept"
  unless s == (← heapStr k (n + room)) do fail "the string changed"

def testInlineC : IO Unit := do
  let fail := failNow
  -- every path, one call at a time: room 0 to 3 is too little for a word, 4 just enough. A string
  -- is held twice first: a release too many then leaves it alive, and the check reports it
  for n in [0, 1, 37, 4096] do
    for room in [0, 1, 3, 4, 5, 64, 100000] do
      for shared in [false, true] do
        checkPush n room shared
        for k in [0, 1, 2, 5, 40, 5000] do
          for twice in [true, false] do checkAppend n room k shared twice
  for shared in [false, true] do
    for twice in [true, false] do
      checkAppend 4096 0 70000 shared twice; checkAppend 0 400000 70000 shared twice
  -- random writes to one array, as an update makes them: now and then a second holder of the array
  -- appears or goes; a string is appended once or twice, or held twice
  let mut rng : Rng := ⟨20261130⟩
  for run in [0:2000] do
    let (r1, n) := rng.below 40; let (r2, slack) := r1.below 3; let (r3, few) := r2.below 8; rng := r3
    let room := if slack == 0 then 0 else if slack == 1 then few else 4096
    let mut a ← heapBuf n room
    let mut ref ← heapBuf n room
    let mut held : Array (ByteArray × ByteArray) := #[]
    for step in [0:30] do
      let (r1, share) := rng.below 4; let (r2, kind) := r1.below 4; let (r3, x) := r2.below 0x7fffffff; rng := r3
      if share == 0 then held := held.push (a, ref)
      if share == 1 then held := #[]
      if kind == 0 then
        let w := (x * 2654435761 % 4294967296).toUInt32
        a := pushU32 a w
        ref := refPushU32 ref w
      else
        let s ← heapStr (if x % 16 == 0 then x % 600 else x % 24) x
        let twin := if kind == 3 then some s else none
        a := appendUtf8 a s
        ref := refAppendUtf8 ref s
        if kind == 2 then
          a := appendUtf8 a s
          ref := refAppendUtf8 ref s
        unless (← exclusive s) == (kind != 3) do fail s!"run {run}, step {step}: the string's reference count changed"
        if let some t := twin then
          unless t == s do fail s!"run {run}, step {step}: the string's second holder has another string"
      if a != ref then fail s!"run {run}, step {step}: {a.size} bytes that differ from the specification's {ref.size}"
    for (x, y) in held do
      if x != y then fail s!"run {run}: an array with a second holder changed"
  -- an array and a string that several threads hold
  let arr ← heapBuf 37 4096
  let str ← heapStr 300 5
  let tasks ← (List.range 4).mapM fun t => IO.asTask (prio := .dedicated) do
    let mut bad := 0
    for i in [0:2000] do
      let x := (t * 1000003 + i).toUInt32
      if pushU32 arr x != refPushU32 arr x then bad := bad + 1
      if appendUtf8 arr str != refAppendUtf8 arr str then bad := bad + 1
      -- this thread's own array, with room and without, and the shared string
      let room := if i % 2 == 0 then 2048 else 0
      if appendUtf8 (← heapBuf (i % 50) room) str != refAppendUtf8 (← heapBuf (i % 50) room) str then bad := bad + 1
    return bad
  for t in tasks do
    match t.get with
    | .ok bad => if bad != 0 then fail s!"{bad} results on objects shared between threads differ from the specification"
    | .error e => fail s!"a thread failed: {e}"
  -- The threads have ended and given up what they held (the runtime releases a task's closure
  -- before it sets the task's result), so one reference to each object is left, this function's:
  -- the count field reads -1. A call that released the string without taking a reference first,
  -- or kept a reference to the string or to the array, shows here
  let (strCount, arrCount) := (← countNow str, ← countNow arr)
  unless strCount == -1 do
    fail s!"the string shared between threads does not have exactly one reference left (count field {strCount}, want -1)"
  unless arrCount == -1 do
    fail s!"the array shared between threads does not have exactly one reference left (count field {arrCount}, want -1)"
  unless arr == (← heapBuf 37 4096) && str == (← heapStr 300 5) do fail "an object shared between threads changed"
  IO.println "  inline C against its specification (bytes and reference counts): ok"

def main : IO UInt32 := do
  IO.println "leanui tests"
  testInlineC
  testEncoding
  testRender
  testRenderNames
  testPlanner 20000
  testCounter
  testLazy
  testKeyContract
  testSharedEmpty
  testLoopPairs
  testLists .keyed 400
  testLists .positional 400
  testLists .keyedLazy 400
  testLists .keyedLazyNoId 400
  testSharedSubs
  testVoid
  IO.println "all passed"
  return 0
