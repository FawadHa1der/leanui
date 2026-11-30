module
public import LeanUI.Server.Page
import all LeanUI.Server.Page
/-!
# `jsonString`, for every string (SPIKE)

`LeanUI.Server.jsonString` writes the boot parameters inside `<script type="application/json">`.
On the live site this is the function the request path goes through
(examples/SiteServer.lean passes it as `flags`).
-/
@[expose] public section
namespace LeanUI.Proofs.BootJson
open LeanUI.Server

/-- Hex digit `k` (from the right) of `n`, as `jsonString` writes it. -/
def hexD (n k : Nat) : Char :=
  Char.ofNat (if (n >>> (4 * k)) % 16 < 10 then 48 + (n >>> (4 * k)) % 16 else 87 + (n >>> (4 * k)) % 16)

/-- What `jsonString` writes for one character. -/
def jsonChar (c : Char) : List Char :=
  if c = '"' then ['\\', '"']
  else if c = '\\' then ['\\', '\\']
  else if c = '\n' then ['\\', 'n']
  else if c = '\r' then ['\\', 'r']
  else if c = '\t' then ['\\', 't']
  else if c = '<' then ['\\', 'u', '0', '0', '3', 'c']
  else if c = '>' then ['\\', 'u', '0', '0', '3', 'e']
  else if c = '&' then ['\\', 'u', '0', '0', '2', '6']
  else if c.val < 0x20 ∨ c.val = 0x2028 ∨ c.val = 0x2029 then
    ['\\', 'u', hexD c.val.toNat 3, hexD c.val.toNat 2, hexD c.val.toNat 1, hexD c.val.toNat 0]
  else [c]

theorem jsonString_toList (s : String) :
    (jsonString s).toList = '"' :: s.toList.flatMap jsonChar ++ ['"'] := by
  unfold jsonString
  simp only [String.toList_append]
  rw [String.foldl_eq_foldl_toList]
  generalize s.toList = l
  have hq : "\"".toList = ['"'] := by simp
  rw [hq]
  congr 1
  rw [show ('"' :: List.flatMap jsonChar l) = "\"".toList ++ List.flatMap jsonChar l by simp]
  generalize "\"" = acc
  induction l generalizing acc with
  | nil => simp
  | cons c l ih =>
    rw [List.foldl_cons, ih, List.flatMap_cons, ← List.append_assoc]
    congr 1
    split
    all_goals first
      | (simp [String.toList_append, jsonChar]; done)
      | (rename_i h1 h2 h3 h4 h5 h6 h7 h8
         have e1 : c ≠ '"' := fun h => h1 h
         have e2 : c ≠ '\\' := fun h => h2 h
         have e3 : c ≠ '\n' := fun h => h3 h
         have e4 : c ≠ '\r' := fun h => h4 h
         have e5 : c ≠ '\t' := fun h => h5 h
         have e6 : c ≠ '<' := fun h => h6 h
         have e7 : c ≠ '>' := fun h => h7 h
         have e8 : c ≠ '&' := fun h => h8 h
         simp only [jsonChar, e1, e2, e3, e4, e5, e6, e7, e8, ↓reduceIte]
         by_cases hc : c.val < 0x20 ∨ c.val = 0x2028 ∨ c.val = 0x2029
         · have hb : (decide (c.val < 0x20) || c.val == 0x2028 || c.val == 0x2029) = true := by
             simpa [or_assoc] using hc
           simp only [hb, hc, ↓reduceIte]
           simp [hexD, String.toList_append]
         · have hb : ¬ (decide (c.val < 0x20) || c.val == 0x2028 || c.val == 0x2029) = true := by
             simpa [or_assoc] using hc
           simp only [hb, hc, ↓reduceIte]
           simp [String.toList_push])

/-- A character that cannot end or open anything inside `<script>`, and that a JSON string may
hold unescaped unless it is `"` or `\\`: not `<`, `>`, `&`, not a control character, not a line
separator. -/
def scriptSafe (x : Char) : Bool :=
  x != '<' && x != '>' && x != '&' && decide (0x20 ≤ x.val) && x.val != 0x2028 && x.val != 0x2029

theorem hexD_mem (n k : Nat) :
    hexD n k ∈ ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'] := by
  unfold hexD
  have h : (n >>> (4 * k)) % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize (n >>> (4 * k)) % 16 = v at h
  have key : ∀ v : Fin 16, Char.ofNat (if v.val < 10 then 48 + v.val else 87 + v.val) ∈
      ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'] := by decide
  exact key ⟨v, h⟩

theorem scriptSafe_hexD (n k : Nat) : scriptSafe (hexD n k) = true := by
  have key : ∀ x ∈ ['0', '1', '2', '3', '4', '5', '6', '7', '8', '9', 'a', 'b', 'c', 'd', 'e', 'f'],
      scriptSafe x = true := by decide
  exact key _ (hexD_mem n k)

theorem scriptSafe_jsonChar (c x : Char) (hx : x ∈ jsonChar c) : scriptSafe x = true := by
  have lit : ∀ (l : List Char), (∀ y ∈ l, scriptSafe y = true) → x ∈ l → scriptSafe x = true :=
    fun l h hx => h x hx
  unfold jsonChar at hx
  split at hx
  · exact lit _ (by decide) hx
  split at hx
  · exact lit _ (by decide) hx
  split at hx
  · exact lit _ (by decide) hx
  split at hx
  · exact lit _ (by decide) hx
  split at hx
  · exact lit _ (by decide) hx
  split at hx
  · exact lit _ (by decide) hx
  split at hx
  · exact lit _ (by decide) hx
  split at hx
  · exact lit _ (by decide) hx
  split at hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | exact scriptSafe_hexD _ _
  · have hx := List.mem_singleton.mp hx; subst hx
    simp_all [scriptSafe, UInt32.not_lt]

/-- **Nothing a visitor sends can leave the boot script.** For every string, `jsonString` writes
only characters that are inert inside `<script>`: no `<` (so no `</script>` and no `<!--`), no
`>`, no `&`, no control character, no U+2028/U+2029. -/
theorem jsonString_scriptSafe (s : String) : ∀ x ∈ (jsonString s).toList, scriptSafe x = true := by
  rw [jsonString_toList]
  intro x hx
  simp only [List.mem_cons, List.mem_append, List.mem_flatMap, List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | ⟨c, _, hc⟩) | rfl
  · rfl
  · exact scriptSafe_jsonChar c x hc
  · rfl

theorem jsonString_no_lt (s : String) : '<' ∉ (jsonString s).toList :=
  fun h => by simpa [scriptSafe] using jsonString_scriptSafe s _ h

/-! ## Reading it back: a specification decoder for a JSON string body (RFC 8259, section 7) -/

def hexVal (c : Char) : Option Nat :=
  if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (c.toNat - 48)
  else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some (c.toNat - 87)
  else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some (c.toNat - 55)
  else none

/-- The characters between the quotes of a JSON string, decoded. `none`: not a JSON string body
(an unescaped quote or control character, a bad escape) or outside the model (a surrogate
escape). -/
def unjson : List Char → Option (List Char)
  | [] => some []
  | '\\' :: '"' :: r => (unjson r).map ('"' :: ·)
  | '\\' :: '\\' :: r => (unjson r).map ('\\' :: ·)
  | '\\' :: '/' :: r => (unjson r).map ('/' :: ·)
  | '\\' :: 'b' :: r => (unjson r).map ('\x08' :: ·)
  | '\\' :: 'f' :: r => (unjson r).map ('\x0c' :: ·)
  | '\\' :: 'n' :: r => (unjson r).map ('\n' :: ·)
  | '\\' :: 'r' :: r => (unjson r).map ('\r' :: ·)
  | '\\' :: 't' :: r => (unjson r).map ('\t' :: ·)
  | '\\' :: 'u' :: a :: b :: c :: d :: r =>
    match hexVal a, hexVal b, hexVal c, hexVal d with
    | some a, some b, some c, some d =>
      if 0xD800 ≤ a * 4096 + b * 256 + c * 16 + d ∧ a * 4096 + b * 256 + c * 16 + d ≤ 0xDFFF then none
      else (unjson r).map (Char.ofNat (a * 4096 + b * 256 + c * 16 + d) :: ·)
    | _, _, _, _ => none
  | '\\' :: _ => none
  | '"' :: _ => none
  | c :: r => if c.val < 0x20 then none else (unjson r).map (c :: ·)

theorem hexVal_hexD (n k : Nat) : hexVal (hexD n k) = some ((n >>> (4 * k)) % 16) := by
  unfold hexD
  have h : (n >>> (4 * k)) % 16 < 16 := Nat.mod_lt _ (by decide)
  generalize (n >>> (4 * k)) % 16 = v at h
  have key : ∀ v : Fin 16, hexVal (Char.ofNat (if v.val < 10 then 48 + v.val else 87 + v.val)) = some v.val := by
    decide
  exact key ⟨v, h⟩

theorem hex4_value (n : Nat) (h : n < 65536) :
    (n >>> (4 * 3)) % 16 * 4096 + (n >>> (4 * 2)) % 16 * 256 + (n >>> (4 * 1)) % 16 * 16 + (n >>> (4 * 0)) % 16 = n := by
  simp only [Nat.shiftRight_eq_div_pow]
  omega

theorem unjson_jsonChar (c : Char) (r : List Char) : unjson (jsonChar c ++ r) = (unjson r).map (c :: ·) := by
  unfold jsonChar
  split
  · subst_vars; rfl
  split
  · subst_vars; rfl
  split
  · subst_vars; rfl
  split
  · subst_vars; rfl
  split
  · subst_vars; rfl
  split
  · subst_vars; simp [unjson, hexVal]
  split
  · subst_vars; simp [unjson, hexVal]
  split
  · subst_vars; simp [unjson, hexVal]
  split
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
    have hn : c.val.toNat < 32 ∨ c.val.toNat = 0x2028 ∨ c.val.toNat = 0x2029 := by
      rcases h9 with h | h | h
      · exact .inl (by simpa using UInt32.lt_iff_toNat_lt.mp h)
      · exact .inr (.inl (by simp [h]))
      · exact .inr (.inr (by simp [h]))
    have hv := hex4_value c.val.toNat (by omega)
    simp only [List.cons_append, List.nil_append, unjson, hexVal_hexD]
    rw [hv]
    have hns : ¬ (0xD800 ≤ c.val.toNat ∧ c.val.toNat ≤ 0xDFFF) := by omega
    simp only [hns, ↓reduceIte]
    have : Char.ofNat c.val.toNat = c := Char.ofNat_toNat c
    rw [this]
  · rename_i h1 h2 h3 h4 h5 h6 h7 h8 h9
    simp only [List.singleton_append]
    rw [unjson.eq_def]
    split <;> simp_all
    intro h; exact absurd h (UInt32.not_lt.mpr h9.1)

/-- **The boot parameter arrives intact.** For every string, what `jsonString` writes between the
quotes is a JSON string body that decodes to the string. -/
theorem unjson_jsonString (s : String) : unjson (s.toList.flatMap jsonChar) = some s.toList := by
  generalize s.toList = l
  induction l with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons, unjson_jsonChar, ih]; rfl

/-- `jsonString s` is a quote, a JSON string body that decodes to `s`, and a quote. -/
theorem jsonString_roundTrip (s : String) :
    ∃ body, (jsonString s).toList = '"' :: body ++ ['"'] ∧ unjson body = some s.toList :=
  ⟨_, jsonString_toList s, unjson_jsonString s⟩

/-- info: 'LeanUI.Proofs.BootJson.jsonString_roundTrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jsonString_roundTrip
/-- info: 'LeanUI.Proofs.BootJson.jsonString_toList' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jsonString_toList
/-- info: 'LeanUI.Proofs.BootJson.jsonString_scriptSafe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms jsonString_scriptSafe

/-- info: 'LeanUI.Proofs.BootJson.unjson_jsonString' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unjson_jsonString

end LeanUI.Proofs.BootJson
