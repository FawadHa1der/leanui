module
public import Init.Internal.Order.While
/-!
# Spike: a `while` loop with a decreasing measure is a function by recursion

`Lean.Loop.forIn` (what `while` and `repeat` elaborate to) unfolds one step at a time since Lean
4.34 (`Lean.Loop.forIn_eq_of_monadTail`). For `Id` and `Except ε` this turns every loop whose body
decreases a measure whenever it continues into a function defined by well-founded recursion, which
is what proofs need: `LeanUI.Testing.Wire.words` and `Wire.decode` are such loops.
-/
public section
namespace LeanUI.Spike

/-- Run `f` until it says `done`; `hdec` makes this terminate. -/
def iterate {β : Type} {ε : Type} (f : β → Except ε (ForInStep β)) (μ : β → Nat)
    (hdec : ∀ b b', f b = .ok (.yield b') → μ b' < μ b) (b : β) : Except ε β :=
  match _h : f b with
  | .error e => .error e
  | .ok (.done b') => .ok b'
  | .ok (.yield b') => iterate f μ hdec b'
termination_by μ b
decreasing_by exact hdec b b' _h

/-- A `while` loop in `Except ε` whose body decreases `μ` on every `yield` is `iterate`. -/
theorem loop_eq_iterate {β : Type} {ε : Type} (f : β → Except ε (ForInStep β)) (μ : β → Nat)
    (hdec : ∀ b b', f b = .ok (.yield b') → μ b' < μ b) (b : β) :
    Lean.Loop.forIn (m := Except ε) Lean.Loop.mk b (fun _ s => f s) = iterate f μ hdec b := by
  induction b using iterate.induct f μ hdec with
  | case1 b e h =>
    rw [Lean.Loop.forIn_eq_of_monadTail, iterate]
    simp only [h]
    split <;> simp_all <;> rfl
  | case2 b b' h =>
    rw [Lean.Loop.forIn_eq_of_monadTail, iterate]
    simp only [h]
    split <;> simp_all <;> rfl
  | case3 b b' h ih =>
    rw [Lean.Loop.forIn_eq_of_monadTail, iterate]
    simp only [h]
    split <;> simp_all <;> first | rfl | exact ih

end LeanUI.Spike
#print axioms LeanUI.Spike.loop_eq_iterate
