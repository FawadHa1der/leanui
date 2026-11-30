module
public import LeanUI.Html
/-!
# Server-side rendering

`Html.render` prints a view as HTML, so a native Lean server can send a page that is complete
before any wasm loads. The output is also a *hydration contract*: the browser can adopt the
server-rendered nodes instead of recreating them. Hydration walks the DOM in pre-order and must
meet exactly the nodes `mount` allocates, so two things the HTML parser would otherwise lose are
marked with comments: a boundary between adjacent text nodes (`<!--|-->`, or the parser would
merge them) and an empty text node (`<!--t-->`, or it would not exist).

Text and attribute values are escaped (`escapeHtml`). A name cannot be escaped, so it is checked:
a tag name is written only if it is `tagNameOk`, an attribute or property name only if it is
`attrNameOk`, which are names the HTML parser reads back as one name. An attribute or property
with any other name is left out, and an element with any other tag name is written as the element
`x-invalid`, with its attributes and children. This is a check with tests (tests/Main.lean,
tests/Props.lean, tests/browser/fuzz.mjs), not a proof, and it does not make a name from
untrusted input safe: `onclick` and `script` are valid names.
-/
public section
namespace LeanUI

/-- Escape text or an attribute value. `\r` is written as a character reference: the HTML parser
turns every literal `\r` (and `\r\n`) into `\n` before anything else. -/
def escapeHtml (attr : Bool) (acc : String) (s : String) : String :=
  s.foldl (init := acc) fun acc c =>
    if c == '&' then acc ++ "&amp;" else if c == '<' then acc ++ "&lt;" else if c == '>' then acc ++ "&gt;"
    else if attr && c == '"' then acc ++ "&quot;" else if c == '\r' then acc ++ "&#13;" else acc.push c

/-- May byte `b` not stand in a name? In a tag name: tab, line feed, form feed, carriage return,
space, `/`, `>` and NUL, which end a name in the HTML parser or (NUL) are replaced by it. In an
attribute name (`attr`) also `=`, `"`, `'` and `<`. All of them are ASCII, so a name is checked
byte by byte: every byte of a longer UTF-8 sequence is 128 or more. None is above `>` (62), which
is what the first comparison is for: letters need only that one. -/
@[inline] private def refusedNameByte (attr : Bool) (b : UInt8) : Bool :=
  b ≤ 62 && (b == 32 || b == 9 || b == 10 || b == 12 || b == 13 || b == 47 || b == 62 || b == 0 ||
    (attr && (b == 61 || b == 34 || b == 39 || b == 60)))

/-- No byte of `s` from byte `i` on is refused. -/
private def nameBytesOk (attr : Bool) (s : String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then
    if refusedNameByte attr (s.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff] using h)) then false
    else nameBytesOk attr s (i + 1)
  else true
termination_by s.utf8ByteSize - i

/-- Is `s` a tag name `Html.render` writes: an ASCII letter, then no tab, line feed, form feed,
carriage return, space, `/`, `>` or NUL? These are the names the HTML parser reads back as one
tag name (it starts a tag only at a letter, and ends the name at white space, `/` or `>`). -/
def tagNameOk (s : String) : Bool :=
  if h : 0 < s.utf8ByteSize then
    let b := s.getUTF8Byte ⟨0⟩ (by simpa [String.Pos.Raw.lt_iff] using h)
    ((97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90)) && nameBytesOk false s 1
  else false

/-- Is `s` an attribute name `Html.render` writes: not empty, and no tab, line feed, form feed,
carriage return, space, `/`, `>`, `=`, NUL, `"`, `'` or `<`? The HTML parser reads such a name
back as one attribute name (`"`, `'` and `<` it would also read as part of a name, with a parse
error; they are refused all the same). -/
def attrNameOk (s : String) : Bool := s.utf8ByteSize != 0 && nameBytesOk true s 0

/-- Attributes as the DOM ends up with them after `mount`: for a repeated name only the last one
(the HTML parser would keep the first), and a property's initial value only when no attribute
of that name exists. An attribute or property whose name is not `attrNameOk` is not written. -/
private def renderAttrs (acc : String) (attrs : Array (Attr Msg)) : String := Id.run do
  let mut acc := acc
  for h : i in [0:attrs.size] do
    let later (p : Attr Msg → Bool) : Bool := Id.run do
      for j in [i + 1:attrs.size] do
        if p attrs[j]! then return true
      return false
    match attrs[i] with
    | .attr n v =>
      if attrNameOk n && !later (fun | .attr m _ => m == n | _ => false) then
        acc := escapeHtml true (acc ++ " " ++ n ++ "=\"") v ++ "\""
    -- initial property values become attributes, so the page is right before wasm runs
    | .prop n v =>
      if attrNameOk n && !later (fun | .prop m _ => m == n | _ => false) && !attrs.any (fun | .attr m _ => m == n | _ => false) then
        match v with
        | .str x => acc := escapeHtml true (acc ++ " " ++ n ++ "=\"") x ++ "\""
        | .bool true => acc := acc ++ " " ++ n
        | .bool false => pure ()
        | .num x => acc := acc ++ " " ++ n ++ "=\"" ++ toString x ++ "\""
    | _ => pure ()
  return acc

/-- Elements whose first line feed the HTML parser drops. -/
def lfDroppingElements : List String := ["pre", "textarea", "listing"]

partial def Html.renderInto {Msg : Type} (acc : String) : Html Msg → String
  | .text "" => acc ++ "<!--t-->"
  | .text s => escapeHtml false acc s
  | .lazy _ _ r => (r ()).renderInto acc
  | .elem _ tag attrs kids =>
    -- a tag name that is not `tagNameOk` is not written: the element is `x-invalid`
    let tag := if tagNameOk tag then tag else "x-invalid"
    let acc := renderAttrs (acc ++ "<" ++ tag) attrs ++ ">"
    if isVoid tag then acc
    else
      -- force each child once (a lazy child's thunk runs one time)
      let kids := kids.map Html.force
      let acc := match kids[0]? with
        | some (Html.text s) => if s.startsWith "\n" && lfDroppingElements.contains tag then acc ++ "\n" else acc
        | _ => acc
      let (acc, _) := kids.foldl (init := (acc, false)) fun (acc, prevText) k =>
        let isText := match k with | Html.text _ => true | _ => false
        let acc := if prevText && isText then acc ++ "<!--|-->" else acc
        (k.renderInto acc, isText)
      acc ++ "</" ++ tag ++ ">"

/-- The view as an HTML string (the container's inner HTML for hydration). -/
def Html.render {Msg : Type} (h : Html Msg) : String := h.renderInto ""

end LeanUI
