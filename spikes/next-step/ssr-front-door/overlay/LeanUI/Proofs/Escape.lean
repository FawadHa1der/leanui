module
public import LeanUI.Render
import all LeanUI.Render
/-!
# `escapeHtml`, for every string (SPIKE; the five statements come from the earlier probe)

Statements about the function that ships (`LeanUI.escapeHtml`, LeanUI/Render.lean), not a copy.
-/
@[expose] public section
namespace LeanUI.Proofs.Escape
open LeanUI

/-- What `escapeHtml` writes for one character. -/
def escChar (attr : Bool) (c : Char) : List Char :=
  if c = '&' then ['&', 'a', 'm', 'p', ';']
  else if c = '<' then ['&', 'l', 't', ';']
  else if c = '>' then ['&', 'g', 't', ';']
  else if attr = true ∧ c = '"' then ['&', 'q', 'u', 'o', 't', ';']
  else if c = '\r' then ['&', '#', '1', '3', ';']
  else [c]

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
    all_goals simp_all [String.toList_append, String.toList_push, List.append_assoc]

theorem not_mem_escChar (attr : Bool) (c x : Char) (hx : x = '<' ∨ x = '>' ∨ x = '\r' ∨ (attr = true ∧ x = '"')) :
    x ∉ escChar attr c := by
  unfold escChar
  repeat' split
  all_goals first
    | (rcases hx with h | h | h | ⟨_, h⟩ <;> subst h <;> simp_all <;> done)
    | (intro h; have h := (List.mem_singleton.mp h); subst h; simp_all)

/-- No `<` survives escaping: escaped text can never open a tag. -/
theorem escapeHtml_no_lt (attr : Bool) (s : String) : '<' ∉ (escapeHtml attr "" s).toList := by
  rw [escapeHtml_toList]
  simp only [String.toList_empty, List.nil_append, List.mem_flatMap, not_exists, not_and]
  exact fun c _ => not_mem_escChar attr c _ (.inl rfl)

/-- No `>` survives either. -/
theorem escapeHtml_no_gt (attr : Bool) (s : String) : '>' ∉ (escapeHtml attr "" s).toList := by
  rw [escapeHtml_toList]
  simp only [String.toList_empty, List.nil_append, List.mem_flatMap, not_exists, not_and]
  exact fun c _ => not_mem_escChar attr c _ (.inr (.inl rfl))

/-- No raw carriage return survives (the HTML input preprocessor would rewrite it). -/
theorem escapeHtml_no_cr (attr : Bool) (s : String) : '\r' ∉ (escapeHtml attr "" s).toList := by
  rw [escapeHtml_toList]
  simp only [String.toList_empty, List.nil_append, List.mem_flatMap, not_exists, not_and]
  exact fun c _ => not_mem_escChar attr c _ (.inr (.inr (.inl rfl)))

/-- In attribute mode no `"` survives: an escaped value can never close its attribute. -/
theorem escapeHtml_attr_no_quote (s : String) : '"' ∉ (escapeHtml true "" s).toList := by
  rw [escapeHtml_toList]
  simp only [String.toList_empty, List.nil_append, List.mem_flatMap, not_exists, not_and]
  exact fun c _ => not_mem_escChar true c _ (.inr (.inr (.inr ⟨rfl, rfl⟩)))

/-- info: 'LeanUI.Proofs.Escape.escapeHtml_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms escapeHtml_toList
/-- info: 'LeanUI.Proofs.Escape.escapeHtml_no_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms escapeHtml_no_lt
/-- info: 'LeanUI.Proofs.Escape.escapeHtml_attr_no_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms escapeHtml_attr_no_quote
/-- info: 'LeanUI.Proofs.Escape.escapeHtml_no_cr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms escapeHtml_no_cr

end LeanUI.Proofs.Escape
