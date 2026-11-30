import TodoMVC
import TodoMVCProofs
open TodoMVC TodoMVC.Proofs

/-- What the host page demands of code it did not write: the function, and a proof that it keeps the
app's invariant (ids distinct and below `nextId`: what the keyed list and `step_inv` rely on). -/
structure Plugin where
  name : String
  run : Model → Model
  safe : ∀ m, Proofs.Inv m → Proofs.Inv (run m)

/-- A visitor's (or a model's) plugin: newest first. Accepted: the proof checks. -/
def newestFirst : Plugin where
  name := "Newest first"
  run m := { m with todos := m.todos.reverse }
  safe m h := by
    obtain ⟨h1, h2⟩ := h
    refine ⟨?_, fun x hx => h2 x ?_⟩
    · have : (ids m.todos).reverse.Nodup := List.pairwise_reverse.2 (h1.imp Ne.symm)
      simpa [ids, List.map_reverse] using this
    · simpa [ids] using hx

def sample : Model := (["a", "b", "c"].foldl (fun m t => step (.newKey "Enter") (step (.field t) m)) {})

def main : IO Unit := do
  let m := newestFirst.run sample
  IO.println s!"{newestFirst.name}: {m.todos.toList.map (·.title)} ids {m.todos.toList.map (·.id)}"
