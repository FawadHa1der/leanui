module
/-!
# A specification tokenizer for the HTML that `LeanUI.Render` writes (SPIKE)

A model of a *fragment* of the WHATWG HTML tokenizer (HTML Standard, section 13.2.5), as a
transducer that consumes one character at a time. It depends on nothing in LeanUI.

The design rule is **partial but never different**: on an input the model does not cover it emits
`Tok.bad` and stops (state `dead`); it is meant never to answer differently from the standard
where it does answer. So a theorem `tokenize s = toks` with no `bad` in `toks` says two things:
`s` stays inside the modelled fragment, and inside it the tokens are `toks`.

Modelled states (the standard's names): data, tag open, end tag open, tag name, before attribute
name, attribute name, after attribute name (merged into "before attribute name", see `attrName`),
before attribute value, attribute value (double-quoted), after attribute value (quoted), markup
declaration open (`<!--` only), comment start, comment, comment end dash, comment end, and
character references restricted to `&amp;` `&lt;` `&gt;` `&quot;` `&#13;`.

Outside the model (`bad`): NUL anywhere, a raw carriage return (the standard's input preprocessing
would rewrite it before tokenizing), every other character reference, single-quoted and unquoted
attribute values, self-closing tags, duplicate attribute names, attributes on end tags, `<` or a
lone `-` inside a comment, DOCTYPE/CDATA/bogus comments, and everything after the start tag of an
element whose content the tree builder switches to RCDATA, RAWTEXT, script data or PLAINTEXT
(`rawTextNames`): the model has no such states.

What is **trusted**: that this file agrees with the standard and with browsers where it answers.
That link is tested (see the spike's `tokfuzz`), not proved.
-/
@[expose] public section
namespace LeanUI.Proofs.Tokenizer

abbrev Attrs := List (List Char × List Char)

/-- A token. Character tokens are single characters, as in the standard (the tree builder merges
them into text nodes). -/
inductive Tok where
  | char (c : Char)
  | start (name : List Char) (attrs : Attrs)
  | close (name : List Char)
  | comment (body : List Char)
  /-- The input left the modelled fragment here. Nothing follows it. -/
  | bad
  deriving DecidableEq, Repr, Inhabited

inductive St where
  | data
  | dead
  | dataRef (buf : List Char)
  | tagOpen
  | endTagOpen
  | tagName (name : List Char)
  | endTagName (name : List Char)
  | beforeAttrName (name : List Char) (attrs : Attrs)
  | attrName (name : List Char) (attrs : Attrs) (n : List Char)
  | beforeAttrValue (name : List Char) (attrs : Attrs) (n : List Char)
  | attrValue (name : List Char) (attrs : Attrs) (n v : List Char)
  | attrRef (name : List Char) (attrs : Attrs) (n v buf : List Char)
  | afterAttrValue (name : List Char) (attrs : Attrs)
  | markup1
  | markup2
  | commentStart
  | comment (body : List Char)
  | commentEndDash (body : List Char)
  | commentEnd (body : List Char)
  deriving DecidableEq, Repr

def bad : St × List Tok := (.dead, [.bad])

/-- The five character references of the model (the text between `&` and `;`). -/
def refChar (buf : List Char) : Option Char :=
  if buf = ['a', 'm', 'p'] then some '&'
  else if buf = ['l', 't'] then some '<'
  else if buf = ['g', 't'] then some '>'
  else if buf = ['q', 'u', 'o', 't'] then some '"'
  else if buf = ['#', '1', '3'] then some '\r'
  else none

/-- Tab, line feed, form feed, space (a carriage return never reaches the tokenizer). -/
def isWs (c : Char) : Bool := c = ' ' ∨ c = '\n' ∨ c = '\t' ∨ c = '\x0c'

/-- A character the tag name state appends. -/
def tagChar (c : Char) : Bool := !isWs c && !(c = '>' ∨ c = '/' ∨ c = '\x00' ∨ c = '\r')

/-- A character the attribute name state appends without a parse error. -/
def attrNameChar (c : Char) : Bool :=
  !isWs c && !(c = '/' ∨ c = '>' ∨ c = '=' ∨ c = '\x00' ∨ c = '\r' ∨ c = '"' ∨ c = '\'' ∨ c = '<')

/-- Elements after whose start tag the tree builder switches the tokenizer away from the data
state (in the HTML namespace). -/
def rawTextNames : List (List Char) :=
  [['t','i','t','l','e'], ['t','e','x','t','a','r','e','a'], ['s','t','y','l','e'], ['x','m','p'],
   ['i','f','r','a','m','e'], ['n','o','e','m','b','e','d'], ['n','o','f','r','a','m','e','s'],
   ['s','c','r','i','p','t'], ['n','o','s','c','r','i','p','t'], ['p','l','a','i','n','t','e','x','t']]

def emitStart (name : List Char) (attrs : Attrs) : St × List Tok :=
  if name ∈ rawTextNames then (.dead, [.start name attrs, .bad]) else (.data, [.start name attrs])

def commentStep (body : List Char) (c : Char) : St × List Tok :=
  if c = '-' then (.commentEndDash body, [])
  else if c = '<' ∨ c = '\x00' ∨ c = '\r' then bad
  else (.comment (body ++ [c]), [])

/-- One character: the next state and the tokens emitted. -/
def step : St → Char → St × List Tok
  | .dead, _ => (.dead, [])
  | .data, c =>
    if c = '&' then (.dataRef [], [])
    else if c = '<' then (.tagOpen, [])
    else if c = '\x00' ∨ c = '\r' then bad
    else (.data, [.char c])
  | .dataRef buf, c =>
    if c = ';' then (match refChar buf with | some ch => (.data, [.char ch]) | none => bad)
    else (.dataRef (buf ++ [c]), [])
  | .tagOpen, c =>
    if c = '!' then (.markup1, [])
    else if c = '/' then (.endTagOpen, [])
    else if c.isAlpha then (.tagName [c.toLower], [])
    else bad
  | .endTagOpen, c => if c.isAlpha then (.endTagName [c.toLower], []) else bad
  | .tagName name, c =>
    if tagChar c then (.tagName (name ++ [c.toLower]), [])
    else if isWs c then (.beforeAttrName name [], [])
    else if c = '>' then emitStart name []
    else bad
  | .endTagName name, c =>
    if tagChar c then (.endTagName (name ++ [c.toLower]), [])
    else if c = '>' then (.data, [.close name])
    else bad
  | .beforeAttrName name attrs, c =>
    if attrNameChar c then (.attrName name attrs [c.toLower], [])
    else if isWs c then (.beforeAttrName name attrs, [])
    else if c = '>' then emitStart name attrs
    else bad
  -- Leaving the name is where the standard drops a duplicate attribute: outside the model. The
  -- standard's "after attribute name" state is "before attribute name" with the valueless
  -- attribute finished, except for `=`, which is outside the model there.
  | .attrName name attrs n, c =>
    if attrNameChar c then (.attrName name attrs (n ++ [c.toLower]), [])
    else if n ∈ attrs.map Prod.fst then bad
    else if c = '=' then (.beforeAttrValue name attrs n, [])
    else if isWs c then (.beforeAttrName name (attrs ++ [(n, [])]), [])
    else if c = '>' then emitStart name (attrs ++ [(n, [])])
    else bad
  | .beforeAttrValue name attrs n, c => if c = '"' then (.attrValue name attrs n [], []) else bad
  | .attrValue name attrs n v, c =>
    if c = '"' then (.afterAttrValue name (attrs ++ [(n, v)]), [])
    else if c = '&' then (.attrRef name attrs n v [], [])
    else if c = '\x00' ∨ c = '\r' then bad
    else (.attrValue name attrs n (v ++ [c]), [])
  | .attrRef name attrs n v buf, c =>
    if c = ';' then
      (match refChar buf with | some ch => (.attrValue name attrs n (v ++ [ch]), []) | none => bad)
    else (.attrRef name attrs n v (buf ++ [c]), [])
  | .afterAttrValue name attrs, c =>
    if isWs c then (.beforeAttrName name attrs, [])
    else if c = '>' then emitStart name attrs
    else bad
  | .markup1, c => if c = '-' then (.markup2, []) else bad
  | .markup2, c => if c = '-' then (.commentStart, []) else bad
  | .commentStart, c => if c = '-' ∨ c = '>' then bad else commentStep [] c
  | .comment body, c => commentStep body c
  | .commentEndDash body, c => if c = '-' then (.commentEnd body, []) else bad
  | .commentEnd body, c => if c = '>' then (.data, [.comment body]) else bad

/-- Run the machine over a string: the final state and all tokens emitted. -/
def steps (st : St) : List Char → St × List Tok
  | [] => (st, [])
  | c :: cs => ((steps (step st c).1 cs).1, (step st c).2 ++ (steps (step st c).1 cs).2)

/-- End of input is inside the model only between tokens. -/
def eof : St → List Tok
  | .data => []
  | .dead => []
  | _ => [.bad]

/-- The tokens of a whole input, starting in the data state. -/
def tokenize (cs : List Char) : List Tok := (steps .data cs).2 ++ eof (steps .data cs).1

end LeanUI.Proofs.Tokenizer
