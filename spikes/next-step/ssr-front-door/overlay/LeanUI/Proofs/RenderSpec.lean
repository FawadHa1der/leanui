module
public import LeanUI.Render
public import LeanUI.Proofs.Escape
import all LeanUI.Html
import all LeanUI.Render
/-!
# What `Html.render` writes, character by character (SPIKE)

Equations for the real `Html.renderInto` and `renderAttrs`, as lists of characters and without
accumulators: `render_text`, `render_lazy`, `render_elem`, `render_force`. Nothing here knows
about tokenizers.
-/
namespace LeanUI.Proofs.RenderSpec
open LeanUI LeanUI.Proofs.Escape
variable {Msg : Type}

@[expose] public section

def isText : Html Msg → Bool
  | .text _ => true
  | _ => false

/-- `<!--|-->`: the boundary between two adjacent text nodes. -/
def marker : List Char := ['<', '!', '-', '-', '|', '-', '-', '>']
/-- `<!--t-->`: an empty text node. -/
def emptyText : List Char := ['<', '!', '-', '-', 't', '-', '-', '>']

/-- Children (already forced) as `render` writes them; `prev`: the previous one was a text. -/
def kidsChars (prev : Bool) : List (Html Msg) → List Char
  | [] => []
  | k :: ks => (if prev && isText k then marker else []) ++ k.render.toList ++ kidsChars (isText k) ks

/-- Does `render` write an extra line feed after the start tag (`pre`, `textarea`, `listing`)? -/
def lfNeeded (tag : String) (kids : Array (Html Msg)) : Bool :=
  match ((kids.map Html.force)[0]? : Option (Html Msg)) with
  | some (Html.text s) => s.startsWith "\n" && lfDroppingElements.contains tag
  | _ => false

/-- One attribute as `render` writes it. -/
inductive AUnit where
  /-- ` n="v"`, the value escaped. -/
  | quoted (n v : String)
  /-- ` n` (a property that is `true`). -/
  | bare (n : String)
  /-- ` n="x"` for a numeric property: `toString x` is written as is, **not** escaped. -/
  | num (n : String) (x : Float)

def AUnit.chars : AUnit → List Char
  | .quoted n v => ' ' :: n.toList ++ '=' :: '"' :: v.toList.flatMap (escChar true) ++ ['"']
  | .bare n => ' ' :: n.toList
  | .num n x => ' ' :: n.toList ++ '=' :: '"' :: (toString x).toList ++ ['"']

def isAttrNamed (n : String) : Attr Msg → Bool
  | .attr m _ => m == n
  | _ => false

def isPropNamed (n : String) : Attr Msg → Bool
  | .prop m _ => m == n
  | _ => false

/-- Is there an entry satisfying `p` after position `i`? -/
def later (attrs : Array (Attr Msg)) (i : Nat) (p : Attr Msg → Bool) : Bool :=
  (List.range' (i + 1) (attrs.size - (i + 1))).any fun j => p attrs[j]!

/-- What `render` writes for position `i` of `attrs`: the last `attr` of each name; the last
`prop` of each name unless an `attr` of that name exists (and nothing for `false`). -/
def unitAt (attrs : Array (Attr Msg)) (i : Nat) : Option AUnit :=
  match attrs[i]! with
  | .attr n v => if later attrs i (isAttrNamed n) then none else some (.quoted n v)
  | .prop n v =>
    if later attrs i (isPropNamed n) || attrs.any (isAttrNamed n) then none
    else match v with
      | .str x => some (.quoted n x)
      | .bool true => some (.bare n)
      | .bool false => none
      | .num x => some (.num n x)
  | _ => none

/-- The attributes `render` writes, in order. -/
def units (attrs : Array (Attr Msg)) : List AUnit := (List.range' 0 attrs.size).filterMap (unitAt attrs)

end

/-! ## Private lemmas (they mention the private `renderAttrs`) -/

/-- One step of the children fold in `renderInto`. -/
def kidStep (x : String × Bool) (k : Html Msg) : String × Bool :=
  (k.renderInto (if x.2 && isText k then x.1 ++ "<!--|-->" else x.1), isText k)

/-- The search loop of `later`, without its continuation. -/
theorem anyLoop (p : Nat → Bool) (l : List Nat) :
    (forIn (m := Id) l ((none : Option Bool), ()) fun j _ =>
        if p j = true then pure (ForInStep.done (some true, ())) else pure (ForInStep.yield (none, ())))
      = pure (if l.any p then some true else none, ()) := by
  induction l with
  | nil => rfl
  | cons j js ih =>
    rw [List.forIn_cons]
    by_cases h : p j = true
    · simp [h]
    · simp only [h, Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or]
      exact ih

/-- A loop whose body always yields is a fold. -/
theorem forIn'_yield {α β : Type} (l : List α) (f : (a : α) → a ∈ l → β → Id (ForInStep β)) (g : β → α → β)
    (h : ∀ a m b, f a m b = pure (ForInStep.yield (g b a))) (init : β) :
    forIn' l init f = pure (l.foldl g init) := by
  have : f = fun a _ b => pure (ForInStep.yield (g b a)) := by funext a m b; exact h a m b
  subst this
  simp

/-- What one iteration of `renderAttrs` does to the accumulator. -/
def stepAttr (attrs : Array (Attr Msg)) (s : String) (a : Nat) : String :=
  match unitAt attrs a with
  | none => s
  | some (.quoted n v) => escapeHtml true (s ++ " " ++ n ++ "=\"") v ++ "\""
  | some (.bare n) => s ++ " " ++ n
  | some (.num n x) => s ++ " " ++ n ++ "=\"" ++ toString x ++ "\""

theorem renderAttrs_eq_foldl (acc : String) (attrs : Array (Attr Msg)) :
    renderAttrs acc attrs = (List.range' 0 attrs.size).foldl (stepAttr attrs) acc := by
  unfold renderAttrs
  simp only [Std.Legacy.Range.forIn'_eq_forIn'_range', Std.Legacy.Range.forIn_eq_forIn_range', anyLoop]
  have hsz : ∀ a : Nat, ([a:attrs.size] : Std.Legacy.Range).size = attrs.size - a := by
    intro a; simp [Std.Legacy.Range.size]
  simp only [hsz]
  rw [forIn'_yield (g := stepAttr attrs)]
  · rfl
  · intro a m s
    have ha : a < attrs.size := by simpa using (List.mem_range'_1.mp m).2
    have hget : attrs[a]! = attrs[a] := getElem!_pos attrs a ha
    split
    · rename_i n v heq
      generalize hb : List.any _ _ = b
      have hb' : later attrs a (isAttrNamed n) = b := by
        rw [← hb]; unfold later; congr 1 <;> (funext j; cases attrs[j]! <;> rfl)
      unfold stepAttr unitAt
      rw [hget, heq]
      simp only [hb']
      cases b <;> rfl
    · rename_i n v heq
      generalize hb : List.any _ _ = b
      generalize hc : Array.any attrs _ = c
      have hb' : later attrs a (isPropNamed n) = b := by
        rw [← hb]; unfold later; congr 1 <;> (funext j; cases attrs[j]! <;> rfl)
      have hc' : attrs.any (isAttrNamed n) = c := by
        rw [← hc]; congr 1 <;> (funext x; cases x <;> rfl)
      unfold stepAttr unitAt
      rw [hget, heq]
      simp only [hb', hc']
      cases b <;> cases c <;> first | rfl | (cases v <;> first | rfl | (rename_i t; cases t <;> rfl))
    · rename_i x h1 h2
      unfold stepAttr unitAt
      rw [hget]
      cases hx : attrs[a] with
      | attr n v => exact absurd hx (h1 n v)
      | prop n v => exact absurd hx (h2 n v)
      | on e h => rfl
      | key k => rfl

theorem stepAttr_toList (attrs : Array (Attr Msg)) (s : String) (a : Nat) :
    (stepAttr attrs s a).toList = s.toList ++ (match unitAt attrs a with | none => [] | some u => u.chars) := by
  unfold stepAttr
  cases unitAt attrs a with
  | none => simp
  | some u => cases u <;> simp [AUnit.chars, escapeHtml_toList, String.toList_append]

theorem foldl_stepAttr (attrs : Array (Attr Msg)) (l : List Nat) (acc : String) :
    (l.foldl (stepAttr attrs) acc).toList = acc.toList ++ (l.filterMap (unitAt attrs)).flatMap AUnit.chars := by
  induction l generalizing acc with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, ih, stepAttr_toList, List.filterMap_cons]
    cases unitAt attrs a <;> simp

/-- The real attribute loop writes exactly `units attrs`. -/
theorem renderAttrs_toList (acc : String) (attrs : Array (Attr Msg)) :
    (renderAttrs acc attrs).toList = acc.toList ++ (units attrs).flatMap AUnit.chars := by
  rw [renderAttrs_eq_foldl, foldl_stepAttr]; rfl

theorem foldl_kidStep (l : List (Html Msg))
    (ih : ∀ k ∈ l, ∀ acc, (k.renderInto acc).toList = acc.toList ++ (k.renderInto "").toList)
    (acc : String) (prev : Bool) :
    (l.foldl kidStep (acc, prev)).1.toList = acc.toList ++ kidsChars prev l := by
  induction l generalizing acc prev with
  | nil => simp [kidsChars]
  | cons k ks ihl =>
    simp only [List.foldl_cons, kidsChars]
    rw [ihl (fun k' hk' => ih k' (List.mem_cons_of_mem _ hk'))]
    simp only [kidStep, Html.render]
    rw [ih k (List.mem_cons_self ..)]
    split <;> simp [marker, String.toList_append]

theorem renderInto_elem (acc : String) (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg)) :
    Html.renderInto acc (.elem ns tag attrs kids) =
      if isVoid tag then renderAttrs (acc ++ "<" ++ tag) attrs ++ ">"
      else ((kids.map Html.force).toList.foldl kidStep
        (renderAttrs (acc ++ "<" ++ tag) attrs ++ ">" ++ (if lfNeeded tag kids then "\n" else ""), false)).1
          ++ "</" ++ tag ++ ">" := by
  rw [Html.renderInto.eq_4]
  split
  · rfl
  · simp only []
    rw [Array.foldl_subtype (g := kidStep) (hf := by intro ⟨a, p⟩ x h; cases x <;> rfl),
      Array.unattach_attach, ← Array.foldl_toList]
    unfold lfNeeded
    generalize (Array.map Html.force kids)[0]? = o
    cases o with
    | none => simp
    | some v =>
      cases v with
      | text s => dsimp only; split <;> simp [*]
      | elem => simp
      | «lazy» => simp

/-- `renderInto` only appends to its accumulator. -/
theorem renderInto_text (acc s : String) :
    (Html.renderInto acc (.text s : Html Msg)).toList =
      acc.toList ++ (if s = "" then emptyText else s.toList.flatMap (escChar false)) := by
  by_cases hs : s = ""
  · subst hs; simp [Html.renderInto.eq_1, String.toList_append, emptyText]
  · rw [Html.renderInto.eq_2 _ _ hs, escapeHtml_toList]; simp [hs]

theorem renderInto_acc_aux (n : Nat) : ∀ (v : Html Msg), v.rank < n →
    ∀ acc, (v.renderInto acc).toList = acc.toList ++ (v.renderInto "").toList := by
  induction n with
  | zero => intro v hv; omega
  | succ n ih =>
    intro v hv acc
    cases v with
    | text s => rw [renderInto_text, renderInto_text]; simp
    | «lazy» k d r =>
      rw [Html.renderInto.eq_3, Html.renderInto.eq_3]
      exact ih (r ()) (by simp only [Html.rank] at hv; omega) acc
    | elem ns tag attrs kids =>
      have hk : ∀ k ∈ (kids.map Html.force).toList, ∀ acc,
          (k.renderInto acc).toList = acc.toList ++ (k.renderInto "").toList := by
        intro k hk
        have := Html.rank_kid ns tag attrs kids k (by simpa using hk)
        exact ih k (by omega)
      rw [renderInto_elem, renderInto_elem]
      split
      · simp [String.toList_append, renderAttrs_toList, List.append_assoc]
      · simp only [String.toList_append, foldl_kidStep _ hk, renderAttrs_toList]
        split <;> simp [List.append_assoc]

end LeanUI.Proofs.RenderSpec

namespace LeanUI.Proofs.RenderSpec
open LeanUI LeanUI.Proofs.Escape
variable {Msg : Type}
public section

/-- `renderInto` only appends to its accumulator. -/
theorem renderInto_toList (v : Html Msg) (acc : String) :
    (v.renderInto acc).toList = acc.toList ++ v.render.toList :=
  renderInto_acc_aux (v.rank + 1) v (Nat.lt_succ_self _) acc

theorem render_text (s : String) :
    (Html.text s : Html Msg).render.toList = if s = "" then emptyText else s.toList.flatMap (escChar false) := by
  simp [Html.render, renderInto_text]

theorem render_lazy (k : Option String) (d : Dep) (r : Unit → Html Msg) :
    (Html.lazy k d r).render = (r ()).render := by
  simp [Html.render, Html.renderInto.eq_3]

theorem render_force (v : Html Msg) : v.force.render = v.render := by
  fun_induction Html.force v with
  | case1 k d r ih => rw [ih, render_lazy]
  | case2 => rfl

theorem isText_force_of_isText (v : Html Msg) (h : isText v = true) : v.force = v := by
  cases v <;> simp_all [isText, Html.force]

/-- An element: its start tag with the attributes `units attrs`, and unless it is void its forced
children and its end tag. -/
theorem render_elem (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg)) :
    (Html.elem ns tag attrs kids).render.toList =
      '<' :: tag.toList ++ (units attrs).flatMap AUnit.chars ++ '>' ::
        (if isVoid tag then []
         else (if lfNeeded tag kids then ['\n'] else []) ++ kidsChars false (kids.map Html.force).toList
            ++ '<' :: '/' :: tag.toList ++ ['>']) := by
  have hk : ∀ k ∈ (kids.map Html.force).toList, ∀ acc,
      (k.renderInto acc).toList = acc.toList ++ (k.renderInto "").toList :=
    fun k _ acc => renderInto_toList k acc
  rw [Html.render, renderInto_elem]
  split
  · simp [String.toList_append, renderAttrs_toList, List.append_assoc]
  · simp only [String.toList_append, foldl_kidStep _ hk, renderAttrs_toList]
    split <;> simp [List.append_assoc]

end
end LeanUI.Proofs.RenderSpec

namespace LeanUI.Proofs.RenderSpec
/-- info: 'LeanUI.Proofs.RenderSpec.render_elem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms render_elem
/-- info: 'LeanUI.Proofs.RenderSpec.render_text' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms render_text
/-- info: 'LeanUI.Proofs.RenderSpec.renderInto_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms renderInto_toList
end LeanUI.Proofs.RenderSpec
