module
public import LeanUI.Html
import all LeanUI.Html
public section
namespace LeanUI.Screen
variable {Msg : Type}

example : isVoid "section" = false := by simp (config := { decide := true })
example (x : List Nat) : (if isVoid "section" then [] else x) = x := by simp (config := { decide := true })
example (x : List Nat) : (if isVoid "input" then [] else x) = [] := by simp (config := { decide := true })

theorem isVoid_eq (tag : String) : isVoid tag = voidElements.contains tag := by
  by_cases h : tag ∈ voidElements
  · simp only [voidElements, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> decide
  · have h' : voidElements.contains tag = false := by simpa using h
    rw [h']
    simp only [voidElements, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
    unfold isVoid
    split <;> simp [h]
end LeanUI.Screen
