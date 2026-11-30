/-! Judge probe: does LeanUI's `appendUtf8` inline C (verbatim from LeanUI/Patch.lean) keep the
ownership contract of `lean_string_to_utf8` on this toolchain? The slow path calls it on a BORROWED
string. Each round: a fresh heap string `s` (rc 1), a buffer that is shared (so the slow path runs),
then `s` is used again. -/
@[extern c inline "({ lean_object *a_ = #1; lean_object *s_ = #2; size_t n_ = lean_sarray_size(a_); \
  size_t k_ = lean_string_size(s_) - 1; \
  if (LEAN_LIKELY(lean_is_exclusive(a_) && lean_sarray_capacity(a_) - n_ >= k_)) { \
    __builtin_memcpy(lean_sarray_cptr(a_) + n_, lean_string_cstr(s_), k_); lean_to_sarray(a_)->m_size = n_ + k_; \
  } else { \
    extern lean_object *lean_string_to_utf8(lean_object *); \
    extern lean_object *lean_byte_array_copy_slice(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, uint8_t); \
    lean_inc(s_); lean_object *t_ = lean_string_to_utf8(s_); \
    a_ = lean_byte_array_copy_slice(t_, lean_box(0), a_, lean_box(n_), lean_box(k_), 0); lean_dec_ref(t_); \
  } a_; })"]
def appendUtf8 (b : ByteArray) (s : @& String) : ByteArray := b ++ s.toUTF8

@[noinline] def mk (n : Nat) : String := "h-" ++ toString n ++ String.ofList (List.replicate 40 'x')

@[noinline] def round (i : Nat) : IO Nat := do
  let s := mk i
  let shared := ByteArray.emptyWithCapacity 8      -- too small: the slow path runs
  let keep := shared                               -- and shared, so not exclusive either
  let b1 := appendUtf8 shared s
  let b2 := appendUtf8 keep s
  -- `s` is still owned here and used after both calls
  return b1.size + b2.size + s.length + (if s.startsWith "h-" then 1 else 1000000)

def main (args : List String) : IO Unit := do
  let n := (args.head? >>= String.toNat?).getD 200000
  let mut total := 0
  for i in [0:n] do
    total := total + (← round i)
  IO.println s!"rounds {n}, checksum {total}"
