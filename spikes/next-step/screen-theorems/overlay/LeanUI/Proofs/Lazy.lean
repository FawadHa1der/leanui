module
public import LeanUI.Html
public import LeanUI.Proofs.Screen
import all LeanUI.Html
/-!
# A lazy node cannot go stale (spike)

The diff skips a `lazy` node, rendering and handlers included, when its key and dependencies equal
the mounted node's (`LeanUI.Diff.patchNode`, `sameF`). It does not know which line of the view
built either node. So the obligation on a view is not per call site: *any* two lazy nodes that the
view can build, in two states of one run, with equal key and equal dependencies, must render the
same subtree. `LazySafe` says that for every pair of states; `lazies` lists the lazy nodes of a
view, those inside rendered lazy nodes included.

What this does not show: that the diff only ever skips on equal key and dependencies (it is
`partial`, so nothing about it is proved), and that `Dep`'s `==` is `=`.
-/
@[expose] public section
namespace LeanUI.Screen
variable {Msg : Type}

mutual
/-- Every lazy node of a view as (key, dependencies, what it renders), nested ones included. -/
def lazies : Html Msg → List (Option String × Dep × Html Msg)
  | .text _ => []
  | .elem _ _ _ kids => laziesArr kids
  | .lazy k d r => (k, d, r ()) :: lazies (r ())
def laziesArr : Array (Html Msg) → List (Option String × Dep × Html Msg)
  | ⟨l⟩ => laziesList l
def laziesList : List (Html Msg) → List (Option String × Dep × Html Msg)
  | [] => []
  | k :: ks => lazies k ++ laziesList ks
end

theorem laziesList_eq (l : List (Html Msg)) : laziesList l = l.flatMap lazies := by
  induction l with
  | nil => simp [laziesList]
  | cons k ks ih => simp [laziesList, ih]

@[simp] theorem lazies_text (s : String) : lazies (.text s : Html Msg) = [] := by simp [lazies]
@[simp] theorem lazies_elem (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg)) :
    lazies (.elem ns tag attrs kids) = kids.toList.flatMap lazies := by
  cases kids; simp [lazies, laziesArr, laziesList_eq]
@[simp] theorem lazies_lazy (k : Option String) (d : Dep) (r : Unit → Html Msg) :
    lazies (.lazy k d r) = (k, d, r ()) :: lazies (r ()) := by simp [lazies]

/-- Equal key and dependencies give an equal subtree, for any two lazy nodes of the views of any
two models. (Stronger than the diff needs: it compares the views of two states of one run.) -/
def LazySafe {Model : Type} (view : Model → Html Msg) : Prop :=
  ∀ m m', ∀ l ∈ lazies (view m), ∀ l' ∈ lazies (view m'), l.1 = l'.1 → l.2.1 = l'.2.1 → l.2.2 = l'.2.2

/-! `toDep` loses nothing on the types views depend on. -/
theorem toDep_bool_inj {a b : Bool} (h : (toDep a : Dep) = toDep b) : a = b := by
  cases a <;> cases b <;> simp_all [toDep, Dep.boolTrue, Dep.boolFalse]
theorem toDep_optStr_inj {a b : Option String} (h : (toDep a : Dep) = toDep b) : a = b := by
  cases a <;> cases b <;> simp_all [toDep, Dep.optNone]
theorem toDep_str_inj {a b : String} (h : (toDep a : Dep) = toDep b) : a = b := by
  simpa [toDep] using h
theorem toDep_u64_inj {a b : UInt64} (h : (toDep a : Dep) = toDep b) : a = b := by
  simpa [toDep] using h
theorem toDep_pair {α β : Type} [ToDep α] [ToDep β] (a : α) (b : β) :
    (toDep (a, b) : Dep) = .pair (toDep a) (toDep b) := by exact rfl

/-! ## Walking a view for its lazy nodes -/

theorem forall_lazies_elem {P : Option String × Dep × Html Msg → Prop} {ns : Ns} {tag : String}
    {attrs : Array (Attr Msg)} {kids : Array (Html Msg)} :
    (∀ l ∈ lazies (.elem ns tag attrs kids), P l) ↔ ∀ k ∈ kids, ∀ l ∈ lazies k, P l := by
  simp only [lazies_elem, List.mem_flatMap, Array.mem_toList_iff]
  constructor
  · intro h k hk l hl; exact h l ⟨k, hk, hl⟩
  · rintro h l ⟨k, hk, hl⟩; exact h k hk l hl

theorem forall_lazies_text {P : Option String × Dep × Html Msg → Prop} {s : String} :
    (∀ l ∈ lazies (.text s : Html Msg), P l) ↔ True := by simp

theorem forall_lazies_lazy {P : Option String × Dep × Html Msg → Prop} {k : Option String} {d : Dep}
    {r : Unit → Html Msg} :
    (∀ l ∈ lazies (.lazy k d r), P l) ↔ P (k, d, r ()) ∧ ∀ l ∈ lazies (r ()), P l := by
  simp

/-- Walk a view for its lazy nodes (the conclusion is best an opaque predicate: see `screen_simp`). -/
macro "lazy_simp" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic =>
  `(tactic| simp +contextual [↓forall_lazies_elem, ↓forall_lazies_text, ↓forall_lazies_lazy, ↓forall_mem_map,
      ↓forall_mem_append, ↓forall_mem_push, ↓forall_mem_ite_push, ↓forall_mem_ite, ↓forall_mem_range, $ls,*])

end LeanUI.Screen
