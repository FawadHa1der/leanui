import LeanUI
open LeanUI

/-! Judge probe: can production-shaped engine loops over the real `Html` (a mutual pair with an
index loop, as `shapeFuel`/`kidsFuel` and `mountS`/`mountKids` in LeanUI/Diff.lean are written)
be total definitions, without rewriting them as List recursion?
Measure: a structural `rank`; lexicographic with the loop index. -/
namespace Probe
variable {Msg : Type}

mutual
def rank : Html Msg → Nat
  | .text _ => 0
  | .elem _ _ _ kids => 1 + rankArr kids
  | .lazy _ _ r => 1 + rank (r ())
termination_by structural v => v
def rankArr : Array (Html Msg) → Nat
  | ⟨l⟩ => rankList l
termination_by structural a => a
def rankList : List (Html Msg) → Nat
  | [] => 0
  | k :: ks => rank k + rankList ks
termination_by structural l => l
end

theorem rank_mem_list (l : List (Html Msg)) (k : Html Msg) (h : k ∈ l) : rank k ≤ rankList l := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [rankList]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem rank_getElem (ks : Array (Html Msg)) (i : Nat) (h : i < ks.size) : rank ks[i] ≤ rankArr ks := by
  cases ks with | mk l =>
  simp only [rankArr]
  exact rank_mem_list l _ (by simp)

theorem rankArr_effectiveKids (tag : String) (kids : Array (Html Msg)) :
    rankArr (effectiveKids tag kids) ≤ rankArr kids := by
  unfold effectiveKids
  split
  · exact Nat.le_refl _
  · split
    · simp [rankArr, rankList]
    · exact Nat.le_refl _

mutual
/-- `LeanUI.shapeFuel`, same text, total. -/
def shapeFuelT (f : Nat) (v : Html Msg) : Nat :=
  if f == 0 then 0 else
  match v with
  | .text _ => f - 1
  | .elem _ tag _ kids => kidsFuelT (f - 1) (effectiveKids tag kids) 0
  | .lazy .. => 0
termination_by (rank v, 0)
decreasing_by
  apply Prod.Lex.left
  have := rankArr_effectiveKids tag kids
  simp only [rank]; omega

/-- `LeanUI.kidsFuel`, same text, total. -/
def kidsFuelT (f : Nat) (ks : Array (Html Msg)) (i : Nat) : Nat :=
  if f == 0 then 0 else if h : i < ks.size then kidsFuelT (shapeFuelT f ks[i]) ks (i + 1) else f
termination_by (rankArr ks, ks.size - i + 1)
decreasing_by
  · have := rank_getElem ks i h
    rcases Nat.lt_or_eq_of_le this with h1 | h1
    · exact Prod.Lex.left _ _ h1
    · rw [h1]; apply Prod.Lex.right; omega
  · apply Prod.Lex.right; omega
end

/-- A mount-shaped loop: state passing, recursion into a lazy child, an index loop that returns
the built node (the shape of `mountS` / `mountKids`, without templates). -/
inductive N where
  | text (h : Nat) | elem (h : Nat) (ks : Array N) | lazy (n : N)

mutual
def mountT (v : Html Msg) (next : Nat) : N × Nat :=
  match v with
  | .text _ => (.text next, next + 1)
  | .elem _ tag _ kids => mountKidsT next (effectiveKids tag kids) 0 #[] (next + 1)
  | .lazy _ _ r => let (n, s) := mountT (r ()) next; (.lazy n, s)
termination_by (rank v, 0)
decreasing_by
  · apply Prod.Lex.left
    have := rankArr_effectiveKids tag kids
    simp only [rank]; omega
  · apply Prod.Lex.left; simp only [rank]; omega

def mountKidsT (h : Nat) (kids : Array (Html Msg)) (i : Nat) (ks : Array N) (next : Nat) : N × Nat :=
  if hi : i < kids.size then
    let (n, next) := mountT kids[i] next
    mountKidsT h kids (i + 1) (ks.push n) next
  else (.elem h ks, next)
termination_by (rankArr kids, kids.size - i + 1)
decreasing_by
  · have := rank_getElem kids i hi
    rcases Nat.lt_or_eq_of_le this with h1 | h1
    · exact Prod.Lex.left _ _ h1
    · rw [h1]; apply Prod.Lex.right; omega
  · apply Prod.Lex.right; omega
end


mutual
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


def countFrom (kids : Array (Html Msg)) (i : Nat) : Nat := ((kids.toList.drop i).map count).sum

theorem countList_eq (l : List (Html Msg)) : countList l = (l.map count).sum := by
  induction l with
  | nil => simp [countList]
  | cons k ks ih => simp [countList, ih]

theorem countFrom_zero (kids : Array (Html Msg)) : countFrom kids 0 = countArr kids := by
  cases kids with | mk l => simp [countFrom, countArr, countList_eq]

theorem sum_drop_step (xs : List Nat) (i : Nat) (h : i < xs.length) :
    (xs.drop i).sum = xs[i] + (xs.drop (i + 1)).sum := by
  rw [List.drop_eq_getElem_cons h, List.sum_cons]

theorem countFrom_step (kids : Array (Html Msg)) (i : Nat) (h : i < kids.size) :
    countFrom kids i = count kids[i] + countFrom kids (i + 1) := by
  cases kids with | mk l =>
  have hl : i < l.length := by simpa using h
  have := sum_drop_step (l.map count) i (by simpa using hl)
  simpa [countFrom, List.map_drop] using this

theorem countFrom_done (kids : Array (Html Msg)) (i : Nat) (h : ¬ i < kids.size) : countFrom kids i = 0 := by
  cases kids with | mk l =>
  simp only [countFrom]
  rw [List.drop_eq_nil_of_le (by simpa using h)]
  simp

theorem count_elem' (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg)) :
    count (.elem ns tag attrs kids) = 1 + countFrom (effectiveKids tag kids) 0 := by
  rw [countFrom_zero, count]
  unfold effectiveKids
  cases kids with | mk l =>
  by_cases hv : isVoid tag <;> by_cases he : l = [] <;> simp [hv, he, countArr, countList]

/-- The production-shaped total mount allocates exactly `count v` handles (the Lean half of the
hydration contract: the page claims `count v` nodes in pre-order). -/
theorem mount_next :
    (∀ (v : Html Msg) (next : Nat), (mountT v next).2 = next + count v) ∧
    (∀ (h : Nat) (kids : Array (Html Msg)) (i : Nat) (ks : Array N) (next : Nat),
      (mountKidsT h kids i ks next).2 = next + countFrom kids i) := by
  apply mountT.mutual_induct
  · intro next s
    simp [mountT, count]
  · intro next ns tag attrs kids ih
    rw [mountT, ih, count_elem']; omega
  · intro next key deps r n s hm ih
    rw [mountT, hm]
    simp only [count]
    rw [hm] at ih
    exact ih
  · intro h kids i ks next hi n s hm ih1 ih2
    rw [mountKidsT]
    simp only [hi, ↓reduceDIte, hm]
    rw [ih2, countFrom_step kids i hi]
    rw [hm] at ih1
    simp only at ih1
    omega
  · intro h kids i ks next hi
    rw [mountKidsT]
    simp [hi, countFrom_done kids i hi]

#print axioms mount_next
end Probe
