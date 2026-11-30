/-! Probe: can properties of LeanUI's HTML escaping be proved on the definition as it is written?
`escapeHtml` is copied verbatim from LeanUI/Render.lean:19-22. -/
def escapeHtml (attr : Bool) (acc : String) (s : String) : String :=
  s.foldl (init := acc) fun acc c =>
    if c == '&' then acc ++ "&amp;" else if c == '<' then acc ++ "&lt;" else if c == '>' then acc ++ "&gt;"
    else if attr && c == '"' then acc ++ "&quot;" else if c == '\r' then acc ++ "&#13;" else acc.push c

/-- What one character becomes. -/
def escChar (attr : Bool) (c : Char) : List Char :=
  if c == '&' then "&amp;".toList else if c == '<' then "&lt;".toList else if c == '>' then "&gt;".toList
  else if attr && c == '"' then "&quot;".toList else if c == '\r' then "&#13;".toList else [c]

theorem escapeHtml_toList (attr : Bool) (acc s : String) :
    (escapeHtml attr acc s).toList = acc.toList ++ s.toList.flatMap (escChar attr) := by
  unfold escapeHtml
  rw [String.foldl_eq_foldl_toList]
  generalize s.toList = cs
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldl_cons, List.flatMap_cons]
    rw [ih]
    unfold escChar
    split <;> (try split) <;> (try split) <;> (try split) <;> (try split) <;>
      simp [String.toList_append, String.toList_push, List.append_assoc]

/-- No escaped text contains a character that starts or ends a tag, or a raw carriage return. -/
theorem escapeHtml_no_markup (attr : Bool) (s : String) :
    ∀ c ∈ (escapeHtml attr "" s).toList, c ≠ '<' ∧ c ≠ '>' ∧ c ≠ '\r' ∧ (attr = true → c ≠ '"') := by
  intro c hc
  rw [escapeHtml_toList] at hc
  simp only [String.toList_empty, List.nil_append, List.mem_flatMap] at hc
  obtain ⟨d, _, hd⟩ := hc
  unfold escChar at hd
  repeat' split at hd
  all_goals simp at hd
  all_goals first
    | (subst hd; refine ⟨?_, ?_, ?_, ?_⟩ <;> simp_all; done)
    | (rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp; done)
    | (rcases hd with rfl | rfl | rfl | rfl | rfl <;> simp; done)
    | (rcases hd with rfl | rfl | rfl | rfl <;> simp; done)
#print axioms escapeHtml_toList
#print axioms escapeHtml_no_markup
