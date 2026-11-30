import Std.Data.ExtTreeSet
/-!
# Probe: merge functions that carry their laws

`Merge α` is a merge function together with the proofs that it is commutative, associative and
idempotent. Instances compose (pairs, options, maps as functions, stamped registers), so a model
built from them converges because it type-checks. One generic theorem turns the three laws into
strong eventual consistency.
-/
namespace Probe

class Merge (α : Type) where
  merge : α → α → α
  comm : ∀ a b, merge a b = merge b a
  assoc : ∀ a b c, merge (merge a b) c = merge a (merge b c)
  idem : ∀ a, merge a a = a

infixl:65 " ⊔ " => Merge.merge

namespace Merge
variable {α : Type} [Merge α]

/-- `a` is contained in `b`: merging `a` into `b` changes nothing. -/
def le (a b : α) : Prop := a ⊔ b = b

theorem le_refl (a : α) : le a a := idem a
theorem le_antisymm {a b : α} (h₁ : le a b) (h₂ : le b a) : a = b := by
  unfold le at h₁ h₂; rw [← h₂, comm, h₁]
theorem le_trans {a b c : α} (h₁ : le a b) (h₂ : le b c) : le a c := by
  unfold le at *; rw [← h₂, ← assoc, h₁]
theorem le_merge_left (a b : α) : le a (a ⊔ b) := by unfold le; rw [← assoc, idem]
theorem le_merge_right (a b : α) : le b (a ⊔ b) := by unfold le; rw [comm a b, ← assoc, idem]
theorem merge_le {a b c : α} (h₁ : le a c) (h₂ : le b c) : le (a ⊔ b) c := by
  unfold le at *; rw [assoc, h₂, h₁]

/-- A replica that started at `s` and merged the states `xs`, in that order. -/
def mergeAll (s : α) (xs : List α) : α := xs.foldl (· ⊔ ·) s

theorem le_mergeAll_start (s : α) (xs : List α) : le s (mergeAll s xs) := by
  induction xs generalizing s with
  | nil => exact le_refl s
  | cons x xs ih => exact le_trans (le_merge_left s x) (ih _)

theorem le_mergeAll_of_mem (s : α) (xs : List α) (x : α) (h : x ∈ xs) : le x (mergeAll s xs) := by
  induction xs generalizing s with
  | nil => cases h
  | cons y ys ih =>
    cases h with
    | head => exact le_trans (le_merge_right s x) (le_mergeAll_start _ ys)
    | tail _ h => exact ih _ h

theorem mergeAll_le (s t : α) (xs : List α) (hs : le s t) (h : ∀ x ∈ xs, le x t) : le (mergeAll s xs) t := by
  induction xs generalizing s with
  | nil => exact hs
  | cons y ys ih =>
    exact ih _ (merge_le hs (h y (by simp))) (fun x hx => h x (by simp [hx]))

/-- **Strong eventual consistency.** Two replicas that started from the same state and have
received the same *set* of states are equal: the order of delivery and repeated deliveries do not
matter. -/
theorem sec (s : α) (xs ys : List α) (h : ∀ x, x ∈ xs ↔ x ∈ ys) : mergeAll s xs = mergeAll s ys :=
  le_antisymm
    (mergeAll_le s _ xs (le_mergeAll_start s ys) (fun x hx => le_mergeAll_of_mem s ys x ((h x).1 hx)))
    (mergeAll_le s _ ys (le_mergeAll_start s xs) (fun x hx => le_mergeAll_of_mem s xs x ((h x).2 hx)))

/-- A retry is harmless. -/
theorem merge_retry (s x : α) : s ⊔ x ⊔ x = s ⊔ x := by rw [assoc, idem]

/-- **Which invariants survive offline merges.** A property that only becomes "more true" as
state grows (upward closed) holds after every merge as soon as it holds on one side. -/
theorem upward_closed_stable (P : α → Prop) (hup : ∀ a b, P a → le a b → P b) (a b : α) (ha : P a) :
    P (a ⊔ b) := hup a _ ha (le_merge_left a b)

end Merge

/-! ## Instances: each carries its three proofs -/

instance : Merge Nat := ⟨max, Nat.max_comm, Nat.max_assoc, Nat.max_self⟩
instance : Merge Bool := ⟨(· || ·), Bool.or_comm, Bool.or_assoc, Bool.or_self⟩

instance {α β : Type} [Merge α] [Merge β] : Merge (α × β) where
  merge a b := (a.1 ⊔ b.1, a.2 ⊔ b.2)
  comm a b := by simp [Merge.comm a.1, Merge.comm a.2]
  assoc a b c := by simp [Merge.assoc]
  idem a := by simp [Merge.idem]

instance {α : Type} [Merge α] : Merge (Option α) where
  merge
    | none, b => b
    | a, none => a
    | some a, some b => some (a ⊔ b)
  comm a b := by cases a <;> cases b <;> simp [Merge.comm]
  assoc a b c := by cases a <;> cases b <;> cases c <;> simp [Merge.assoc]
  idem a := by cases a <;> simp [Merge.idem]

/-- A map, as its lookup function: merged key by key. -/
instance {κ α : Type} [Merge α] : Merge (κ → α) where
  merge f g := fun k => f k ⊔ g k
  comm f g := funext fun k => Merge.comm _ _
  assoc f g h := funext fun k => Merge.assoc _ _ _
  idem f := funext fun k => Merge.idem _

/-- A grow-only set, on Std's extensional tree set: a concrete structure whose equality is `=`. -/
instance : Merge (Std.ExtTreeSet Nat) where
  merge a b := a ∪ b
  comm a b := by ext k; simp [Std.ExtTreeSet.mem_union_iff]; exact Or.comm
  assoc a b c := by ext k; simp [Std.ExtTreeSet.mem_union_iff, or_assoc]
  idem a := by ext k; simp [Std.ExtTreeSet.mem_union_iff]

/-- A last-writer-wins register: the later stamp wins; equal stamps merge the values, so the
laws hold without assuming that stamps are unique. -/
structure Stamped (α : Type) where
  stamp : Nat
  value : α
  deriving DecidableEq, Repr

instance {α : Type} [Merge α] : Merge (Stamped α) where
  merge a b := if a.stamp < b.stamp then b else if b.stamp < a.stamp then a else ⟨a.stamp, a.value ⊔ b.value⟩
  comm a b := by
    by_cases h₁ : a.stamp < b.stamp <;> by_cases h₂ : b.stamp < a.stamp <;> simp [h₁, h₂]
    · omega
    · exact ⟨by omega, Merge.comm _ _⟩
  assoc a b c := by
    rcases Nat.lt_trichotomy a.stamp b.stamp with h₁ | h₁ | h₁ <;>
    rcases Nat.lt_trichotomy b.stamp c.stamp with h₂ | h₂ | h₂ <;>
    rcases Nat.lt_trichotomy a.stamp c.stamp with h₃ | h₃ | h₃ <;>
    first
    | omega
    | (simp [h₁, h₂, h₃, Nat.lt_asymm, Nat.lt_irrefl, Merge.assoc]; done)
    | (simp [h₁, h₂, h₃, Nat.lt_irrefl, Merge.assoc]; try omega)
  idem a := by simp [Merge.idem]

/-! ## A model that converges because it type-checks -/

/-- A sign-up sheet: for each (person, shift), a stamped tick; and the set of people who joined. -/
abbrev Sheet := ((Nat × Nat) → Option (Stamped Bool)) × Std.ExtTreeSet Nat

example : Merge Sheet := inferInstance
/-- Two servers (or a server and an offline phone) that saw the same sheets agree. -/
example (start : Sheet) (xs ys : List Sheet) (h : ∀ x, x ∈ xs ↔ x ∈ ys) :
    Merge.mergeAll start xs = Merge.mergeAll start ys := Merge.sec start xs ys h

/-! ## An invariant that does NOT survive merges, found by evaluation -/

/-- One person, two shifts: ticked or not. "At most one shift" holds on both sides and fails
after the merge, so this rule cannot be kept by merging alone. -/
def atMostOne (s : Bool × Bool) : Bool := !(s.1 && s.2)
example : atMostOne (true, false) = true ∧ atMostOne (false, true) = true ∧
    atMostOne ((true, false) ⊔ (false, true)) = false := by decide

end Probe

#print axioms Probe.Merge.sec
#print axioms Probe.Merge.upward_closed_stable
#print axioms Probe.instMergeStamped
#print axioms Probe.instMergeExtTreeSetNat
