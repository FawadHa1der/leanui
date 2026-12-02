module
public import Std.Data.String.ToNat
public import LeanUI.Sync.Proto
/-!
# The text format of the round trips: decoding gives back what was encoded

Theorems about `LeanUI.Sync.Proto`, the format both the tab and the sequencer use.

* `Proto.unescape_escape`, `Proto.escape_field`: an escaped message holds no space and no line
  break, and unescapes to itself. So no message text can end a field or a row.
* `Proto.decodeRows_encodeRows`: rows of fields that hold no space and no line break come back
  as they were (this is `String.toList_split_intercalate` of Lean's library, used twice).
* `Proto.decodeJoin_encodeJoin`, `Proto.decodeRequest_encodeRequest`,
  `Proto.decodeReply_encodeReply`: **for every join reply, every request and every reply,
  whatever text its messages hold, decoding the encoding gives it back.** In particular a message
  with a line break stays one message, and a reply says `more` after the round trip exactly if
  it did before.
* `Proto.request_ops_prefix`: the ops of the request a tab builds are a prefix of the tab's
  `Client.outbox`: its own id, its oldest pending messages, numbered from `acked`.
* `Proto.request_fits`: that request carries at most `maxMsgs` messages and at most `maxMsgBytes`
  bytes of them, which are the defaults of a room's limits of the same names.

These are statements about the functions of the format. Not covered: bodies that no encoder
wrote (the decoders are total, and what they make of such a body is not specified here), that
the body of the request the program sends is within the `maxBytes` of the server it talks to
(`tests/Sync.lean` checks the largest ones against the default), and that the text arrives
unchanged.

No `sorry`, standard axioms only: the `#guard_msgs` blocks at the end check that on every
`lake build` for each theorem named above.
-/
@[expose] public section
namespace LeanUI.Sync.Proto

/-! ## Messages as fields -/

theorem foldl_unescapeStep (cs acc : List Char) :
    (cs.flatMap escapeChar).foldl unescapeStep (acc, false) = (cs.reverse ++ acc, false) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons, List.foldl_append]
    have : (escapeChar c).foldl unescapeStep (acc, false) = (c :: acc, false) := by
      unfold escapeChar
      split
      · next h => subst h; simp [unescapeStep]
      · split
        · next h => subst h; simp [unescapeStep]
        · split
          · next h => subst h; simp [unescapeStep]
          · next h _ _ => simp [unescapeStep, h]
    rw [this, ih]; simp

/-- **An escaped message unescapes to itself**, whatever it holds. -/
theorem unescape_escape (s : String) : unescape (escape s) = s := by
  simp [unescape, escape, foldl_unescapeStep]

/-- A field: text with no space and no line break in it. -/
def Field (s : String) : Prop := ' ' ∉ s.toList ∧ '\n' ∉ s.toList

/-- **An escaped message is a field**: no space and no line break is left in it. -/
theorem escape_field (s : String) : Field (escape s) := by
  have h : ∀ c, c = ' ' ∨ c = '\n' → c ∉ (escape s).toList := by
    intro c hc
    simp only [escape, String.toList_ofList, List.mem_flatMap, not_exists, not_and]
    intro x _ hx
    unfold escapeChar at hx
    rcases hc with rfl | rfl <;> (repeat' split at hx) <;> simp_all <;> exact absurd hx.symm ‹_›
  exact ⟨h _ (.inl rfl), h _ (.inr rfl)⟩

/-- A number in decimal is a field. -/
theorem nat_field (n : Nat) : Field (toString n) := by
  have h : ∀ c ∈ (toString n).toList, c.isDigit := by
    intro c hc
    rw [Nat.toString_eq_repr, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  exact ⟨fun hc => by simpa using h _ hc, fun hc => by simpa using h _ hc⟩

theorem toNat?_toString (n : Nat) : (toString n).toNat? = some n := by
  rw [Nat.toString_eq_repr]; exact Nat.toNat?_repr n

/-! ## Rows of fields -/

theorem mem_intercalate {α : Type} {sep : List α} {ls : List (List α)} {a : α} (h : a ∈ sep.intercalate ls) :
    a ∈ sep ∨ ∃ l ∈ ls, a ∈ l := by
  induction ls with
  | nil => simp at h
  | cons l ls ih =>
    cases ls with
    | nil => exact .inr ⟨l, by simp, by simpa using h⟩
    | cons l' ls =>
      simp only [List.intercalate_cons_cons, List.mem_append] at h
      rcases h with (h | h) | h
      · exact .inr ⟨l, by simp, h⟩
      · exact .inl h
      · rcases ih h with h | ⟨m, hm, ha⟩
        · exact .inl h
        · exact .inr ⟨m, List.mem_cons_of_mem _ hm, ha⟩

/-- **Rows of fields come back as they were**: at least one row, at least one field in each row,
and no space and no line break in any field. -/
theorem decodeRows_encodeRows (rows : List (List String)) (hne : rows ≠ [])
    (hrows : ∀ row ∈ rows, row ≠ [] ∧ ∀ f ∈ row, Field f) : decodeRows (encodeRows rows) = rows := by
  unfold decodeRows encodeRows
  have h1 := String.toList_split_intercalate (c := '\n') (l := rows.map fun row => " ".intercalate row) (by
    intro s hs hc
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hs
    rw [String.toList_intercalate] at hc
    rcases mem_intercalate hc with h | ⟨l, hl, hcl⟩
    · simp at h
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hl
      exact ((hrows row hrow).2 f hf).2 hcl)
  have e1 : String.singleton '\n' = "\n" := rfl
  rw [e1] at h1
  simp only [h1, List.map_eq_nil_iff, hne, ↓reduceIte, List.map_map]
  conv => rhs; rw [← List.map_id rows]
  apply List.map_congr_left
  intro row hrow
  have h2 := String.toList_split_intercalate (c := ' ') (l := row) fun f hf => ((hrows row hrow).2 f hf).1
  have e2 : String.singleton ' ' = " " := rfl
  rw [e2] at h2
  simp only [Function.comp, id, h2, (hrows row hrow).1, ↓reduceIte]

/-! ## Join, request, reply -/

/-- **A join reply comes back as it was.** -/
theorem decodeJoin_encodeJoin (j : Join) : decodeJoin (encodeJoin j) = some j := by
  unfold decodeJoin encodeJoin
  rw [decodeRows_encodeRows _ (by simp)]
  · simp only [toNat?_toString, Option.bind_eq_bind, Option.bind_some]
  · intro row hrow
    simp only [List.mem_singleton] at hrow
    subst hrow
    refine ⟨by simp, fun f hf => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact nat_field _

theorem mapM_decodeMsg (ms : List String) : (ms.map fun m => [escape m]).mapM decodeMsg = some ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    rw [List.map_cons, List.mapM_cons, ih]
    simp [decodeMsg, unescape_escape]

/-- **A request comes back as it was**, whatever text its messages hold: the same numbers, and
the same messages, as many as there were and in the same order. -/
theorem decodeRequest_encodeRequest (q : Request) : decodeRequest (encodeRequest q) = some q := by
  unfold decodeRequest encodeRequest
  rw [decodeRows_encodeRows _ (by simp)]
  · simp only [toNat?_toString, mapM_decodeMsg, Option.bind_eq_bind, Option.bind_some]
  · intro row hrow
    simp only [List.mem_cons, List.mem_map] at hrow
    rcases hrow with rfl | ⟨m, _, rfl⟩
    · refine ⟨by simp, fun f hf => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl | rfl | rfl <;> exact nat_field _
    · refine ⟨by simp, fun f hf => ?_⟩
      simp only [List.mem_singleton] at hf
      subst hf
      exact escape_field m

theorem mapM_decodeEntry (es : List (Nat × String)) :
    (es.map fun e => [toString e.1, escape e.2]).mapM decodeEntry = some es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.map_cons, List.mapM_cons, ih]
    simp [decodeEntry, unescape_escape]

/-- `more` as it is written is a field, and is read back as it was. -/
theorem more_field (b : Bool) : Field (if b then "1" else "0") := by
  cases b <;> exact ⟨by decide, by decide⟩

theorem decodeMore_encode (b : Bool) : decodeMore (if b then "1" else "0") = some b := by
  cases b <;> rfl

/-- **A reply comes back as it was**, whatever text its entries hold: the same epoch, start and
`more`, and the same entries, each with its sender, as many as there were and in the same
order. -/
theorem decodeReply_encodeReply (r : Reply) : decodeReply (encodeReply r) = some r := by
  unfold decodeReply encodeReply
  rw [decodeRows_encodeRows _ (by simp)]
  · simp only [toNat?_toString, decodeMore_encode, mapM_decodeEntry, Option.bind_eq_bind, Option.bind_some]
  · intro row hrow
    simp only [List.mem_cons, List.mem_map] at hrow
    rcases hrow with rfl | ⟨e, _, rfl⟩
    · refine ⟨by simp, fun f hf => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl | rfl
      · exact nat_field _
      · exact nat_field _
      · exact more_field _
    · refine ⟨by simp, fun f hf => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl
      · exact nat_field _
      · exact escape_field _

/-! ## The request a tab builds -/

theorem fitting_eq_take (n budget : Nat) (ms : List String) : ∃ k, fitting n budget ms = ms.take k := by
  induction ms generalizing n budget with
  | nil => exact ⟨0, by cases n <;> simp [fitting]⟩
  | cons m rest ih =>
    cases n with
    | zero => exact ⟨0, by simp [fitting]⟩
    | succ n =>
      rw [fitting]
      split
      · obtain ⟨k, hk⟩ := ih n (budget - m.utf8ByteSize)
        exact ⟨k + 1, by simp [hk]⟩
      · exact ⟨0, by simp⟩

theorem fitting_fits (n budget : Nat) (ms : List String) :
    (fitting n budget ms).length ≤ n ∧ bytes (fitting n budget ms) ≤ budget := by
  induction ms generalizing n budget with
  | nil => cases n <;> simp [fitting, bytes]
  | cons m rest ih =>
    cases n with
    | zero => simp [fitting, bytes]
    | succ n =>
      rw [fitting]
      split
      · obtain ⟨h1, h2⟩ := ih n (budget - m.utf8ByteSize)
        simp only [bytes, List.length_cons, List.map_cons, List.sum_cons] at h2 ⊢
        omega
      · simp [bytes]

/-- **A request carries a prefix of the outbox**: the ops of the request a tab builds are the
first ops the tab has to send (`Client.outbox`), under its own id and numbered from `acked`. -/
theorem request_ops_prefix {σ : Type} (epoch secret : Nat) (c : Client σ String) :
    (request epoch secret c).ops <+: c.outbox := by
  obtain ⟨k, hk⟩ := fitting_eq_take maxMsgs maxMsgBytes c.pending
  simp only [Request.ops, request, hk, Client.outbox]
  refine List.IsPrefix.map _ ?_
  conv => rhs; rw [← List.take_append_drop k c.pending, List.zipIdx_append]
  exact List.prefix_append _ _

/-- **A request a tab builds is within the tab's two bounds**: at most `maxMsgs` messages, and at
most `maxMsgBytes` bytes of them (as UTF-8, before escaping). These are the defaults of a room's
limits of the same names, so its gate does not refuse the request for either. -/
theorem request_fits {σ : Type} (epoch secret : Nat) (c : Client σ String) :
    (request epoch secret c).msgs.length ≤ maxMsgs ∧ bytes (request epoch secret c).msgs ≤ maxMsgBytes :=
  fitting_fits maxMsgs maxMsgBytes c.pending

/-! ## Axiom audit (checked on every build) -/

/-- info: 'LeanUI.Sync.Proto.unescape_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms unescape_escape
/-- info: 'LeanUI.Sync.Proto.escape_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms escape_field
/-- info: 'LeanUI.Sync.Proto.decodeRows_encodeRows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decodeRows_encodeRows
/-- info: 'LeanUI.Sync.Proto.decodeJoin_encodeJoin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decodeJoin_encodeJoin
/-- info: 'LeanUI.Sync.Proto.decodeRequest_encodeRequest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decodeRequest_encodeRequest
/-- info: 'LeanUI.Sync.Proto.decodeReply_encodeReply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms decodeReply_encodeReply
/-- info: 'LeanUI.Sync.Proto.request_ops_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms request_ops_prefix
/-- info: 'LeanUI.Sync.Proto.request_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms request_fits

end LeanUI.Sync.Proto
