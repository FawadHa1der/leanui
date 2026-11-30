import TodoMVC
import TodoMVCProofs
open TodoMVC TodoMVC.Proofs
structure Plugin where
  name : String
  run : Model → Model
  safe : ∀ m, Proofs.Inv m → Proofs.Inv (run m)
/-- A plugin that duplicates every todo (so two rows share a key). No proof exists; `sorry` is the only
way to write one, and the gate refuses it (`--run` stops on the error below when sorry is an error). -/
def duplicate : Plugin where
  name := "Duplicate all"
  run m := { m with todos := m.todos ++ m.todos }
  safe m h := by
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, ?_⟩
    · simp [ids]; simpa [ids] using h1
    · intro x hx; exact h2 x (by simpa [ids] using hx)
def main : IO Unit := IO.println "loaded"
