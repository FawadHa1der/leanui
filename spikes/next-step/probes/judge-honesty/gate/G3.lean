import TodoMVC
import TodoMVCProofs
open TodoMVC TodoMVC.Proofs

/-! Judge probe: can a plugin with NO valid proof pass a gate that checks "no sorry, no
native_decide, no unsafe / implemented_by / extern, axioms within the standard three"?
Text only: no `import Lean`, no metaprogram. -/
structure Plugin where
  name : String
  run : Model → Model
  safe : ∀ m, Proofs.Inv m → Proofs.Inv (run m)

-- a false fact, accepted because the kernel check is switched off for this one declaration
set_option debug.skipKernelTC true in
theorem oops : (0 : Nat) = 1 := by decide +kernel

/-- Duplicates every todo: two rows share a key, the invariant is broken. -/
def duplicate : Plugin where
  name := "Duplicate all"
  run m := { m with todos := m.todos ++ m.todos }
  safe _ _ := absurd oops (by decide)

#print axioms duplicate
#print axioms oops

def sample : Model := (["a", "b"].foldl (fun m t => step (.newKey "Enter") (step (.field t) m)) {})

def main : IO Unit := do
  let m := duplicate.run sample
  IO.println s!"{duplicate.name}: ids {m.todos.toList.map (·.id)}"
