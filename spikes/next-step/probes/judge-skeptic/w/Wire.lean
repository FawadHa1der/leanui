/-!
# Probe: a wire codec that carries its round-trip law

`dec (enc a ++ rest) = some (a, rest)`: decoding what was encoded gives the value back and leaves
the rest of the input untouched, so codecs compose. Words are `Nat`s here (the real one would be
the command buffer's u32 words and string area).
-/
namespace Probe

class Wire (α : Type) where
  enc : α → List Nat
  dec : List Nat → Option (α × List Nat)
  law : ∀ a rest, dec (enc a ++ rest) = some (a, rest)

instance : Wire Nat := ⟨fun n => [n], fun | n :: r => some (n, r) | [] => none, fun _ _ => rfl⟩

instance : Wire Bool where
  enc b := [if b then 1 else 0]
  dec | 0 :: r => some (false, r) | 1 :: r => some (true, r) | _ => none
  law b rest := by cases b <;> rfl

instance {α β} [Wire α] [Wire β] : Wire (α × β) where
  enc p := Wire.enc p.1 ++ Wire.enc p.2
  dec w := match Wire.dec w with
    | none => none
    | some (a, r) => match Wire.dec r with
      | none => none
      | some (b, r') => some ((a, b), r')
  law p rest := by simp [List.append_assoc, Wire.law]

instance {α} [Wire α] : Wire (Option α) where
  enc | none => [0] | some a => 1 :: Wire.enc a
  dec | 0 :: r => some (none, r)
      | 1 :: r => (match Wire.dec r with | none => none | some (a, r') => some (some a, r'))
      | _ => none
  law o rest := by cases o <;> simp [Wire.law]

def decList {α} [Wire α] : Nat → List Nat → Option (List α × List Nat)
  | 0, w => some ([], w)
  | n + 1, w => match Wire.dec w with
    | none => none
    | some (a, r) => match decList n r with
      | none => none
      | some (as, r') => some (a :: as, r')

def encList {α} [Wire α] : List α → List Nat
  | [] => []
  | a :: as => Wire.enc a ++ encList as

theorem decList_encList {α} [Wire α] (as : List α) (rest : List Nat) :
    decList as.length (encList as ++ rest) = some (as, rest) := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [decList, encList, List.append_assoc, Wire.law, ih]

instance {α} [Wire α] : Wire (List α) where
  enc as := as.length :: encList as
  dec | n :: r => decList n r | [] => none
  law as rest := by simp [decList_encList]

/-- A sync op on the wire: (client, seq, (id, title-as-words), done?) — the law by instance search. -/
example : Wire (Nat × Nat × (Nat × List Nat) × Option Bool) := inferInstance
example (ops : List (Nat × Nat × Option Bool)) : Wire.dec (Wire.enc ops) = some (ops, []) := by
  simpa using Wire.law ops []
end Probe
#print axioms Probe.decList_encList
