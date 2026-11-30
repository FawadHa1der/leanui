module
import all LeanUI.Render
/-! Probe: statements about the real `escapeHtml`, proved. -/
namespace LeanUI.Proofs.Probe
open LeanUI

/-- What `escapeHtml` writes for one character. -/
def escChar (attr : Bool) (c : Char) : List Char :=
  if c == '&' then "&amp;".toList else if c == '<' then "&lt;".toList else if c == '>' then "&gt;".toList
  else if attr && c == '"' then "&quot;".toList else if c == '\r' then "&#13;".toList else [c]

/-- `escapeHtml` is a character-by-character substitution appended to `acc`. -/
theorem escapeHtml_toList (attr : Bool) (acc s : String) :
    (escapeHtml attr acc s).toList = acc.toList ++ s.toList.flatMap (escChar attr) := by
  unfold escapeHtml
  rw [String.foldl_eq_foldl_toList]
  generalize s.toList = l
  induction l generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih]
    unfold escChar
    repeat' split
    all_goals simp [String.toList_append, String.toList_push, List.append_assoc]

/-- No `<` survives escaping: escaped text can never open a tag. -/
theorem escapeHtml_no_lt (attr : Bool) (s : String) : '<' ∉ (escapeHtml attr "" s).toList := by
  rw [escapeHtml_toList]
  simp only [String.toList_empty, List.nil_append, List.mem_flatMap, not_exists, not_and]
  intro c _
  unfold escChar
  repeat' split
  all_goals first
    | (simp_all; done)
    | (intro h; have h := (List.mem_singleton.mp h).symm; subst h; simp_all)

/-- In attribute mode no `"` survives: an escaped value can never close its attribute. -/
theorem escapeHtml_attr_no_quote (s : String) : '"' ∉ (escapeHtml true "" s).toList := by
  rw [escapeHtml_toList]
  simp only [String.toList_empty, List.nil_append, List.mem_flatMap, not_exists, not_and]
  intro c _
  unfold escChar
  repeat' split
  all_goals first
    | (simp_all; done)
    | (intro h; have h := (List.mem_singleton.mp h).symm; subst h; simp_all)

/-- No raw carriage return survives (the HTML input preprocessor would rewrite it). -/
theorem escapeHtml_no_cr (attr : Bool) (s : String) : '\r' ∉ (escapeHtml attr "" s).toList := by
  rw [escapeHtml_toList]
  simp only [String.toList_empty, List.nil_append, List.mem_flatMap, not_exists, not_and]
  intro c _
  unfold escChar
  repeat' split
  all_goals first
    | (simp_all; done)
    | (intro h; have h := (List.mem_singleton.mp h).symm; subst h; simp_all)

/-- A decoder for exactly the references `escapeHtml` writes: the character-reference step of the
HTML tokenizer's data / attribute-value states, restricted to those five references. -/
def unesc : List Char → List Char
  | '&' :: 'a' :: 'm' :: 'p' :: ';' :: r => '&' :: unesc r
  | '&' :: 'l' :: 't' :: ';' :: r => '<' :: unesc r
  | '&' :: 'g' :: 't' :: ';' :: r => '>' :: unesc r
  | '&' :: 'q' :: 'u' :: 'o' :: 't' :: ';' :: r => '"' :: unesc r
  | '&' :: '#' :: '1' :: '3' :: ';' :: r => '\r' :: unesc r
  | c :: r => c :: unesc r
  | [] => []

theorem unesc_escChar (attr : Bool) (c : Char) (r : List Char) :
    unesc (escChar attr c ++ r) = c :: unesc r := by
  unfold escChar
  repeat' split
  all_goals first
    | (simp_all [unesc]; done)
    | (rename_i h1 h2 h3 h4 h5
       have hc : c ≠ '&' := by simpa using h1
       simp only [List.singleton_append]
       rw [unesc.eq_def]
       split <;> simp_all)

/-- Round trip: decoding the references gives the text back, for every string. -/
theorem unesc_escapeHtml (attr : Bool) (s : String) :
    unesc (escapeHtml attr "" s).toList = s.toList := by
  rw [escapeHtml_toList]
  simp only [String.toList_empty, List.nil_append]
  generalize s.toList = l
  induction l with
  | nil => simp [unesc]
  | cons c cs ih => rw [List.flatMap_cons, unesc_escChar, ih]

#print axioms unesc_escapeHtml
#print axioms escapeHtml_no_cr
#print axioms escapeHtml_no_lt
#print axioms escapeHtml_attr_no_quote
end LeanUI.Proofs.Probe
