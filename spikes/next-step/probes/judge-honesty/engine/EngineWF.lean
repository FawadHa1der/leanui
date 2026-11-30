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

#print axioms shapeFuelT
#print axioms mountT
#check @mountT.eq_def
end Probe
