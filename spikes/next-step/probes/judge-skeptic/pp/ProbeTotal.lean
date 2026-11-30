module
import all LeanUI.Html
import all LeanUI.Render
/-! Probe: total (kernel-visible) functions over the real `Html` type (nested through `Array`,
with `lazy` thunks), and a first induction over them. -/
namespace LeanUI.Proofs.Probe
open LeanUI
variable {Msg : Type}

mutual
/-- `LeanUI.countNodes`, total: the DOM nodes a view produces (what hydration claims). -/
def count : Html Msg → Nat
  | .text _ => 1
  | .elem _ tag _ kids => if isVoid tag then 1 else 1 + countArr kids
  | .lazy _ _ r => count (r ())
termination_by structural v => v
def countArr : Array (Html Msg) → Nat
  | ⟨l⟩ => countList l
termination_by structural a => a
def countList : List (Html Msg) → Nat
  | [] => 0
  | k :: ks => count k + countList ks
termination_by structural l => l
end

mutual
/-- `Html.renderInto`, total, on character lists (same markers, same escaping function). -/
def render : Html Msg → String
  | .text "" => "<!--t-->"
  | .text s => escapeHtml false "" s
  | .lazy _ _ r => render (r ())
  | .elem _ tag _attrs kids =>
    if isVoid tag then "<" ++ tag ++ ">" else "<" ++ tag ++ ">" ++ renderArr kids ++ "</" ++ tag ++ ">"
termination_by structural v => v
def renderArr : Array (Html Msg) → String
  | ⟨l⟩ => renderList false l
termination_by structural a => a
def renderList (prevText : Bool) : List (Html Msg) → String
  | [] => ""
  | k :: ks =>
    let isText := match k.force with | .text _ => true | _ => false
    (if prevText && isText then "<!--|-->" else "") ++ render k ++ renderList isText ks
termination_by structural l => l
end

/-- Every view produces at least one DOM node. -/
theorem count_pos (v : Html Msg) : 0 < count v := by
  induction v using count.induct (motive_2 := fun _ => True) (motive_3 := fun _ => True) with
  | case1 => simp [count]
  | case2 _ tag _ kids h => simp [count, h]
  | case3 _ tag _ kids h _ => simp only [count, h]; simp; omega
  | case4 _ _ r ih => simpa [count] using ih
  | case5 => trivial
  | case6 => trivial
  | case7 => trivial

theorem count_elem (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg)) :
    count (.elem ns tag attrs kids) = 1 + ((effectiveKids tag kids).toList.map count).sum := by
  have hl : ∀ l : List (Html Msg), countList l = (l.map count).sum := by
    intro l; induction l with
    | nil => simp [countList]
    | cons k ks ih => simp [countList, ih]
  rw [count]
  unfold effectiveKids
  cases kids with | mk l =>
  by_cases hv : isVoid tag <;> by_cases he : l = [] <;> simp [hv, he, countArr, hl]

#print axioms count_pos
#print axioms count_elem

/-- Statement probe (type-checks, not proved here): the server's HTML never contains a `<` that
does not start one of its own tags or markers. Stated on the total mirror `render`. -/
def StatementProbe : Prop :=
  ∀ (v : Html Msg), ((render v).toList.filter (· == '<')).length =
    ((render v).toList.filter (· == '>')).length
end LeanUI.Proofs.Probe
