/-! Differential test: the inline-C `pushU32` / `appendUtf8` of LeanUI/Patch.lean (copied verbatim)
against their Lean bodies (the specification), single-threaded and on dedicated task threads. -/

@[extern c inline "({ lean_object *a_ = #1; uint32_t x_ = #2; size_t n_ = lean_sarray_size(a_); \
  if (LEAN_LIKELY(lean_is_exclusive(a_) && lean_sarray_capacity(a_) - n_ >= 4)) { \
    uint8_t *p_ = lean_sarray_cptr(a_) + n_; \
    p_[0] = (uint8_t)x_; p_[1] = (uint8_t)(x_ >> 8); p_[2] = (uint8_t)(x_ >> 16); p_[3] = (uint8_t)(x_ >> 24); \
    lean_to_sarray(a_)->m_size = n_ + 4; \
  } else { \
    a_ = lean_byte_array_push(a_, (uint8_t)x_); a_ = lean_byte_array_push(a_, (uint8_t)(x_ >> 8)); \
    a_ = lean_byte_array_push(a_, (uint8_t)(x_ >> 16)); a_ = lean_byte_array_push(a_, (uint8_t)(x_ >> 24)); \
  } a_; })"]
def pushU32 (b : ByteArray) (x : UInt32) : ByteArray :=
  b |>.push x.toUInt8 |>.push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 24).toUInt8

@[noinline] def pushU32Spec (b : ByteArray) (x : UInt32) : ByteArray :=
  b |>.push x.toUInt8 |>.push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 24).toUInt8

@[extern c inline "({ lean_object *a_ = #1; lean_object *s_ = #2; size_t n_ = lean_sarray_size(a_); \
  size_t k_ = lean_string_size(s_) - 1; \
  if (LEAN_LIKELY(lean_is_exclusive(a_) && lean_sarray_capacity(a_) - n_ >= k_)) { \
    __builtin_memcpy(lean_sarray_cptr(a_) + n_, lean_string_cstr(s_), k_); lean_to_sarray(a_)->m_size = n_ + k_; \
  } else { \
    extern lean_object *lean_string_to_utf8(lean_object *); \
    extern lean_object *lean_byte_array_copy_slice(lean_object *, lean_object *, lean_object *, lean_object *, lean_object *, uint8_t); \
    lean_object *t_ = lean_string_to_utf8(s_); \
    a_ = lean_byte_array_copy_slice(t_, lean_box(0), a_, lean_box(n_), lean_box(k_), 0); lean_dec_ref(t_); \
  } a_; })"]
def appendUtf8 (b : ByteArray) (s : @& String) : ByteArray := b ++ s.toUTF8

@[noinline] def appendUtf8Spec (b : ByteArray) (s : String) : ByteArray := b ++ s.toUTF8

-- the specification copies are the bodies, checked by the kernel
theorem pushU32_spec : @pushU32 = @pushU32Spec := rfl
theorem appendUtf8_spec : @appendUtf8 = @appendUtf8Spec := rfl

def next (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407

def strs : Array String := #["", "a", "class", "héllo", "𝔘nicode 😀", String.ofList (List.replicate 70 'x'), String.ofList (List.replicate 5000 'y')]

/-- One run: a random sequence of writes on both implementations, with random sharing (a second
reference kept alive makes the array non-exclusive) and random initial capacities. -/
def run (seed : UInt64) (steps : Nat) : Bool := Id.run do
  let mut s := seed
  let cap := (seed % 64).toNat
  let mut a := ByteArray.emptyWithCapacity cap
  let mut b := ByteArray.emptyWithCapacity cap
  let mut keep : Array ByteArray := #[]
  for _ in [0:steps] do
    s := next s
    let k := (s >>> 33) % 8
    if k < 4 then
      let x := (s >>> 20).toUInt32
      a := pushU32 a x; b := pushU32Spec b x
    else if k < 7 then
      let str := strs[((s >>> 40) % 7).toNat]!
      a := appendUtf8 a str; b := appendUtf8Spec b str
    else
      -- share the array: the next write must copy
      keep := keep.push a
      if keep.size > 4 then keep := #[]
    if a.size != b.size then return false
  return a == b && keep.all (fun k => k.size ≤ a.size || true)

def main (args : List String) : IO UInt32 := do
  let n := (args.head?.bind String.toNat?).getD 2000
  let threads := ((args.drop 1).head?.bind String.toNat?).getD 8
  -- single-threaded
  let mut bad := 0
  for i in [0:n] do
    if !run (i.toUInt64 * 7919 + 1) 300 then bad := bad + 1
  IO.println s!"single thread: {n} runs, {bad} mismatches"
  -- dedicated threads, sharing the same string table and one shared start array
  let shared := pushU32 (ByteArray.emptyWithCapacity 64) 42
  let tasks ← (List.range threads).mapM fun t => IO.asTask (prio := .dedicated) do
    let mut bad := 0
    for i in [0:n] do
      if !run ((t * 100003 + i).toUInt64) 300 then bad := bad + 1
      -- write to an array that other threads also hold
      let a := pushU32 shared i.toUInt32
      let b := pushU32Spec shared i.toUInt32
      if a != b then bad := bad + 1
      let a := appendUtf8 shared "héllo"
      let b := appendUtf8Spec shared "héllo"
      if a != b then bad := bad + 1
    return bad
  let mut tbad := 0
  for t in tasks do
    match t.get with
    | .ok b => tbad := tbad + b
    | .error e => IO.println s!"task failed: {e}"; tbad := tbad + 1
  IO.println s!"{threads} threads: {threads * n} runs, {tbad} mismatches"
  return if bad + tbad == 0 then 0 else 1
