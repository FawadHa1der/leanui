/-! Probe: an array kept together with its image under `f` (the row views), in step by
construction. Every operation carries its proof, so `ys = xs.map f` can never go stale. -/
structure Cached (α β : Type) (f : α → β) where
  xs : Array α
  ys : Array β
  inv : ys = xs.map f

namespace Cached
variable {α β : Type} {f : α → β}

def empty : Cached α β f := ⟨#[], #[], by simp⟩
def ofArray (xs : Array α) : Cached α β f := ⟨xs, xs.map f, rfl⟩

def push (c : Cached α β f) (x : α) : Cached α β f :=
  ⟨c.xs.push x, c.ys.push (f x), by simp [c.inv]⟩

def set (c : Cached α β f) (i : Nat) (x : α) : Cached α β f :=
  ⟨c.xs.setIfInBounds i x, c.ys.setIfInBounds i (f x), by simp [c.inv]⟩

def eraseIdx (c : Cached α β f) (i : Nat) (h : i < c.xs.size) : Cached α β f :=
  ⟨c.xs.eraseIdx i h, c.ys.eraseIdx i (by simp [c.inv, h]), by
    obtain ⟨xs, ys, rfl⟩ := c; grind⟩

def swap (c : Cached α β f) (i j : Nat) (hi : i < c.xs.size) (hj : j < c.xs.size) : Cached α β f :=
  ⟨c.xs.swap i j hi hj, c.ys.swap i j (by simp [c.inv, hi]) (by simp [c.inv, hj]), by
    obtain ⟨xs, ys, rfl⟩ := c; grind⟩

/-- Change the function at one position's worth of cost: the caller names the positions that
may differ (`p`), every other cached value is kept, which `h` justifies. -/
def refit (c : Cached α β f) (g : α → β) (p : α → Bool) (h : ∀ x, p x = false → g x = f x) : Cached α β g :=
  ⟨c.xs, c.ys.mapIdx fun i y => if hi : i < c.xs.size then (if p c.xs[i] then g c.xs[i] else y) else y, by
    obtain ⟨xs, ys, rfl⟩ := c
    apply Array.ext
    · simp
    · intro i h1 h2
      simp at h1 h2 ⊢
      split
      · split
        · rfl
        · rename_i hp; exact (h _ (by simpa using hp)).symm
      · omega⟩

theorem view_eq (c : Cached α β f) (page : Array β → γ) : page c.ys = page (c.xs.map f) := by rw [c.inv]
end Cached
#print axioms Cached.refit
#print axioms Cached.swap
#print axioms Cached.eraseIdx
