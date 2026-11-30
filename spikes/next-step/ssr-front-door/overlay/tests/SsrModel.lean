import LeanUI
import LeanUI.Proofs.Ssr
import LeanUI.Testing.Gen
import LeanUI.Testing.Ssr
import LeanUI.Testing.Corpus
/-!
SPIKE: the proved statement next to the repo's own random views, and a corpus for comparing the
specification tokenizer with a browser.

  leanui-ssr-model <views> <mutants-per-view> <out.jsonl>

* For each generated view: is it inside the theorem's preconditions (`okB`, a Bool copy of
  `Ssr.Ok` for testing only), and does `tokenize (render v) = toks v` hold?
* Writes, per input string (a rendering, or a mutated rendering), the model's tokens.
-/
open LeanUI LeanUI.Testing LeanUI.Proofs LeanUI.Proofs.Tokenizer LeanUI.Proofs.RenderSpec

def unitWhy (u : AUnit) : Option String :=
  match u with
  | .quoted n v => if !Ssr.attrNameOk n then some "attribute name" else if v.toList.contains '\x00' then some "NUL in value" else none
  | .bare n => if !Ssr.attrNameOk n then some "attribute name" else none
  | .num n x => if !Ssr.attrNameOk n then some "attribute name" else if !(toString x).toList.all Ssr.plainValueChar then some "number prints a special character" else none

def nodupB : List (List Char) → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- Why a view is outside `Ssr.Ok` (first reason found), or `none` when it is inside. -/
partial def whyNot : Html String → Option String
  | .text s => if s.toList.contains '\x00' then some "NUL in text" else none
  | .lazy _ _ r => whyNot (r ())
  | .elem _ tag attrs kids =>
    if !Ssr.tagOk tag then some "tag name"
    else if rawTextNames.contains (Ssr.lower tag) then some "raw-text element"
    else match (units attrs).findSome? unitWhy with
      | some w => some w
      | none =>
        if !nodupB ((units attrs).map (·.tok.1)) then some "attribute names equal after lowercasing"
        else if LeanUI.isVoid tag then none else kids.findSome? whyNot

def tokJson : Tok → String
  | .char c => "[\"c\"," ++ Corpus.json (String.singleton c) ++ "]"
  | .start n as => "[\"s\"," ++ Corpus.json (String.ofList n) ++ ",[" ++
      ",".intercalate (as.map fun (k, v) => "[" ++ Corpus.json (String.ofList k) ++ "," ++ Corpus.json (String.ofList v) ++ "]") ++ "]]"
  | .close n => "[\"e\"," ++ Corpus.json (String.ofList n) ++ "]"
  | .comment b => "[\"m\"," ++ Corpus.json (String.ofList b) ++ "]"
  | .bad => "[\"bad\"]"

def alphabet : Array Char := "<>/=\"'& ;!-\n\tatx&#13;lgmpquo".toList.toArray

/-- One random edit of a string: delete, insert or replace a character, or duplicate a slice. -/
def mutate (s : String) : G String := do
  let cs := s.toList.toArray
  if cs.isEmpty then return s
  let i ← below cs.size
  let c ← pick alphabet
  match ← below 4 with
  | 0 => return String.ofList ((cs.extract 0 i) ++ (cs.extract (i + 1) cs.size)).toList
  | 1 => return String.ofList ((cs.extract 0 i).push c ++ (cs.extract i cs.size)).toList
  | 2 => return String.ofList ((cs.extract 0 i).push c ++ (cs.extract (i + 1) cs.size)).toList
  | _ =>
    let j ← below cs.size
    let (a, b) := (min i j, max i j)
    return String.ofList ((cs.extract 0 b) ++ (cs.extract a cs.size)).toList

def mutateN (html : String) : G String := do
  let k ← between 1 3
  let mut s := html
  for _ in [0:k] do s ← mutate s
  return s

/-! Strings no renderer wrote: markup built from odd names, odd white space, every kind of
character reference and comment, some of it inside the model and much of it outside. -/
def wNames : Array String := #["x", "xy", "x-a", "X1", "xA:b", "x.y", "x\"q", "x'q", "x=q", "x<q", "xé", "x😀", "x&amp;"]
def wAttrNames : Array String := #["a", "b", "data-x", "A", "aB", "a:b", "a.b", "é", "a_b", "a\"b", "a'b", "a<b", "c", "d"]
def wValues : Array String := #["", "v", "a b", "&amp;", "&lt;", "&gt;", "&quot;", "&#13;", "<", ">", "'", "=", "/", "\n", "\t",
  "é", "&apos;", "&", "&amp", "\x00", "\r", ";", "#", "&#x41;", "&#65;", "&AMP;", "&amp;amp;", "x&lt;y", "😀"]
def wSpaces : Array String := #[" ", " ", " ", "\n", "\t", "\x0c", "  ", " \n", ""]
def wTexts : Array String := #["a", " ", "\n", "&amp;", "&lt;", "&gt;", "&quot;", "&#13;", "\"", "'", ">", "=", "/", "é", "&",
  "&x;", "\x00", "\r", "<!--t-->", "<!--|-->", "<!---->", "<!--a-->", "<!--a-b-->", "<!-- x -->", "<!--<-->", "<!-->",
  "<!--->", "<br>", "<br/>", "<hr>", "&amp;lt;", "]]>", "&#13;&#13;", "x", "<!--t--><!--|-->", "&LT;", "&lt", "<", "<1", "< x", "</>", "<?x>"]

partial def genWeird (depth : Nat) : G String := do
  let name ← pick wNames
  let mut s := "<" ++ name
  for _ in [0:← below 4] do
    s := s ++ (← pick wSpaces) ++ (← pick wAttrNames)
    match ← below 5 with
    | 0 => pure ()
    | 1 => s := s ++ "='" ++ (← pick wValues) ++ "'"
    | 2 => s := s ++ "=" ++ (← pick wValues)
    | _ => s := s ++ "=\"" ++ (← pick wValues) ++ (← pick wValues) ++ "\""
  if (← below 12) == 0 then s := s ++ (← pick wSpaces)
  s := s ++ ">"
  for _ in [0:← below 4] do
    if depth > 0 && (← below 3) == 0 then s := s ++ (← genWeird (depth - 1))
    else s := s ++ (← pick wTexts)
  if (← below 15) != 0 then s := s ++ "</" ++ name ++ ">"
  return s

def hexNib (c : UInt8) : UInt8 := if c ≥ 97 then c - 87 else c - 48

/-- `--tokenize in out`: each line of `in` is a string as lower-case hex of its UTF-8; writes the
model's tokens, one JSON line per input (`null` for bytes that are not UTF-8). -/
def tokenizeFile (inp out : String) : IO UInt32 := do
  let mut lines : Array String := #[]
  for l in (← IO.FS.lines inp) do
    let b := l.toUTF8
    let mut bytes := ByteArray.emptyWithCapacity (b.size / 2)
    for i in [0:b.size / 2] do bytes := bytes.push (hexNib b[2 * i]! * 16 + hexNib b[2 * i + 1]!)
    match String.fromUTF8? bytes with
    | some s => lines := lines.push ("[" ++ ",".intercalate ((tokenize s.toList).map tokJson) ++ "]")
    | none => lines := lines.push "null"
  IO.FS.writeFile out ("\n".intercalate lines.toList ++ "\n")
  return 0

def main (args : List String) : IO UInt32 := do
  if args[0]? == some "--tokenize" then return ← tokenizeFile args[1]! args[2]!
  let n := (args[0]? >>= String.toNat?).getD 600
  let m := (args[1]? >>= String.toNat?).getD 0
  let out := args[2]?
  let plain := args[3]? == some "plain"
  let weird := (args[4]? >>= String.toNat?).getD 0
  let mut inside := 0; let mut insideAgree := 0; let mut outsideAgree := 0; let mut outsideBad := 0; let mut outsideOther := 0
  let mut insideHazard := 0
  let mut whys : Std.HashMap String Nat := {}
  let mut lines : Array String := #[]
  let mut mutN := 0; let mut mutInModel := 0
  for i in [0:n] do
    let cfg : Config := if plain then { svgPct := 0, mathPct := 0, dupAttrPct := if i % 2 == 0 then 12 else 0 }
      else if i % 4 == 2 then { hazards := true } else if i % 4 == 3 then Config.chaos else {}
    let (t, rng) := (genTree cfg).run' (Rng.ofCase 2026 i)
    let v := t.toHtml'
    let html := v.render
    let got := tokenize html.toList
    let want := Ssr.toks v
    let agree := decide (got = want)
    let hz := (Ssr.hazards t).size
    match whyNot v with
    | none =>
      inside := inside + 1
      if agree then insideAgree := insideAgree + 1
      if hz > 0 then insideHazard := insideHazard + 1
    | some w =>
      whys := whys.insert w (whys.getD w 0 + 1)
      if agree then outsideAgree := outsideAgree + 1
      else if got.contains .bad then outsideBad := outsideBad + 1
      else outsideOther := outsideOther + 1
    lines := lines.push s!"\{\"i\":{i},\"kind\":\"view\",\"inside\":{(whyNot v).isNone},\"hazards\":{hz},\"html\":{Corpus.json html},\"toks\":[{",".intercalate (got.map tokJson)}]}"
    -- mutants of the rendering: strings no view produced
    let mut r := rng
    for _ in [0:m] do
      let (s, r') := (mutateN html).run' r
      r := r'
      let ts := tokenize s.toList
      mutN := mutN + 1
      if !ts.contains .bad then mutInModel := mutInModel + 1
      lines := lines.push s!"\{\"i\":{i},\"kind\":\"mutant\",\"inside\":false,\"hazards\":{hz},\"html\":{Corpus.json s},\"toks\":[{",".intercalate (ts.map tokJson)}]}"
  let mut weirdIn := 0
  for i in [0:weird] do
    let (s, _) := (genWeird 2).run' (Rng.ofCase 777 i)
    let ts := tokenize s.toList
    if !ts.contains .bad then weirdIn := weirdIn + 1
    lines := lines.push s!"\{\"i\":{i},\"kind\":\"weird\",\"inside\":false,\"hazards\":0,\"html\":{Corpus.json s},\"toks\":[{",".intercalate (ts.map tokJson)}]}"
  if weird > 0 then IO.println s!"{weird} hand-grammar strings, {weirdIn} inside the model (no bad token)"
  IO.println s!"{n} generated views (the generator of leanui-props' ssr suite{if plain then ", without SVG/MathML" else ""}, seed 2026)"
  IO.println s!"  inside the theorem's preconditions: {inside}; of those tokenize (render v) = toks v: {insideAgree} (must be all), with a tree-construction hazard (lint): {insideHazard}"
  IO.println s!"  outside: {n - inside}; of those the equation still holds: {outsideAgree}, the model says bad: {outsideBad}, other mismatch: {outsideOther}"
  for (w, k) in whys.toList do IO.println s!"    outside because of {w}: {k}"
  if m > 0 then IO.println s!"  {mutN} mutants, {mutInModel} inside the model (no bad token)"
  if let some f := out then IO.FS.writeFile f ("\n".intercalate lines.toList ++ "\n")
  return if insideAgree == inside then 0 else 1
