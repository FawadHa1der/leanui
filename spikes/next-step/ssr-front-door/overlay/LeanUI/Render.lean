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
-/
public section
namespace LeanUI

/-- Escape text or an attribute value. `\r` is written as a character reference: the HTML parser
turns every literal `\r` (and `\r\n`) into `\n` before anything else. -/
def escapeHtml (attr : Bool) (acc : String) (s : String) : String :=
  s.foldl (init := acc) fun acc c =>
    if c == '&' then acc ++ "&amp;" else if c == '<' then acc ++ "&lt;" else if c == '>' then acc ++ "&gt;"
    else if attr && c == '"' then acc ++ "&quot;" else if c == '\r' then acc ++ "&#13;" else acc.push c

/-- Attributes as the DOM ends up with them after `mount`: for a repeated name only the last one
(the HTML parser would keep the first), and a property's initial value only when no attribute
of that name exists. -/
private def renderAttrs (acc : String) (attrs : Array (Attr Msg)) : String := Id.run do
  let mut acc := acc
  for h : i in [0:attrs.size] do
    let later (p : Attr Msg → Bool) : Bool := Id.run do
      for j in [i + 1:attrs.size] do
        if p attrs[j]! then return true
      return false
    match attrs[i] with
    | .attr n v =>
      if !later (fun | .attr m _ => m == n | _ => false) then
        acc := escapeHtml true (acc ++ " " ++ n ++ "=\"") v ++ "\""
    -- initial property values become attributes, so the page is right before wasm runs
    | .prop n v =>
      if !later (fun | .prop m _ => m == n | _ => false) && !attrs.any (fun | .attr m _ => m == n | _ => false) then
        match v with
        | .str x => acc := escapeHtml true (acc ++ " " ++ n ++ "=\"") x ++ "\""
        | .bool true => acc := acc ++ " " ++ n
        | .bool false => pure ()
        | .num x => acc := acc ++ " " ++ n ++ "=\"" ++ toString x ++ "\""
    | _ => pure ()
  return acc

/-- Elements whose first line feed the HTML parser drops. -/
def lfDroppingElements : List String := ["pre", "textarea", "listing"]

/-! `renderInto` is total (SPIKE): well-founded recursion on a structural rank, in its production
shape (one `Array.map force`, one `Array.foldl`), so theorems can be stated about it. -/
mutual
/-- A structural size: the termination measure of `Html.renderInto`. -/
def Html.rank {Msg : Type} : Html Msg → Nat
  | .text _ => 0
  | .elem _ _ _ kids => 1 + Html.rankArr kids
  | .lazy _ _ r => 1 + Html.rank (r ())
termination_by structural v => v
def Html.rankArr {Msg : Type} : Array (Html Msg) → Nat
  | ⟨l⟩ => Html.rankList l
termination_by structural a => a
def Html.rankList {Msg : Type} : List (Html Msg) → Nat
  | [] => 0
  | k :: ks => Html.rank k + Html.rankList ks
termination_by structural l => l
end

theorem Html.rank_force {Msg : Type} (h : Html Msg) : h.force.rank ≤ h.rank := by
  fun_induction Html.force h with
  | case1 _ _ r ih => simp only [Html.rank]; omega
  | case2 => exact Nat.le_refl _

theorem Html.rank_mem_list {Msg : Type} (l : List (Html Msg)) (k : Html Msg) (h : k ∈ l) :
    k.rank ≤ Html.rankList l := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [Html.rankList]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem Html.rank_kid {Msg : Type} (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg))
    (k : Html Msg) (h : k ∈ kids.map Html.force) : k.rank < (Html.elem ns tag attrs kids).rank := by
  obtain ⟨k', hk', rfl⟩ := Array.mem_map.mp h
  have h1 := Html.rank_force k'
  have h2 := Html.rank_mem_list kids.toList k' (by simpa using hk')
  cases kids with | mk l =>
  simp only [Html.rank, Html.rankArr] at *
  omega

def Html.renderInto {Msg : Type} (acc : String) : Html Msg → String
  | .text "" => acc ++ "<!--t-->"
  | .text s => escapeHtml false acc s
  | .lazy _ _ r => (r ()).renderInto acc
  | .elem _ tag attrs kids =>
    let acc := renderAttrs (acc ++ "<" ++ tag) attrs ++ ">"
    if isVoid tag then acc
    else
      -- force each child once (a lazy child's thunk runs one time)
      let kids := kids.map Html.force
      let acc := match kids[0]? with
        | some (Html.text s) => if s.startsWith "\n" && lfDroppingElements.contains tag then acc ++ "\n" else acc
        | _ => acc
      -- `attach`: each child comes with the proof that it is one of `kids` (for termination)
      let (acc, _) := kids.attach.foldl (init := (acc, false)) fun (acc, prevText) ⟨k, _hk⟩ =>
        let isText := match k with | Html.text _ => true | _ => false
        let acc := if prevText && isText then acc ++ "<!--|-->" else acc
        (k.renderInto acc, isText)
      acc ++ "</" ++ tag ++ ">"
termination_by h => h.rank
decreasing_by
  · simp only [Html.rank]; omega
  · obtain ⟨⟨k', hk'⟩, _, rfl⟩ := Array.mem_map.mp _hk
    exact Html.rank_kid _ _ _ _ _ (Array.mem_map.mpr ⟨k', hk', rfl⟩)

/-- The view as an HTML string (the container's inner HTML for hydration). -/
def Html.render {Msg : Type} (h : Html Msg) : String := h.renderInto ""

end LeanUI
