import LeanUI.Patch
open LeanUI

/-! Differential test of the compiled `LeanUI.pushU32` / `LeanUI.appendUtf8` (inline C) against
their Lean bodies compiled as ordinary Lean (the spec copies below). The two `rfl` theorems tie
the copies to the definitions the kernel sees; they say nothing about the C: that is what the
runs are for.

Unlike the first probe: every string is built at run time (a heap object with a reference count),
is used again after the call, and is sometimes held twice; arrays are exclusive or shared, with no
slack, a few bytes of slack or a lot; a shared array must come out of a write unchanged. -/

@[noinline] def pushU32Spec (b : ByteArray) (x : UInt32) : ByteArray :=
  b |>.push x.toUInt8 |>.push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 24).toUInt8
@[noinline] def appendUtf8Spec (b : ByteArray) (s : String) : ByteArray := b ++ s.toUTF8

theorem pushU32_eq_spec : @pushU32 = @pushU32Spec := rfl
theorem appendUtf8_eq_spec : @appendUtf8 = @appendUtf8Spec := rfl

structure Rng where
  s : UInt64

abbrev R := StateM Rng

@[inline] def rnd (n : Nat) : R Nat := modifyGet fun r =>
  let s : UInt64 := r.s * 6364136223846793005 + 1442695040888963407
  ((s >>> 33).toNat % n, ⟨s⟩)

def alphabet : Array Char := #['a', 'Z', '0', ' ', '"', 'é', 'ß', '→', '漢', '😀', '\n', 'x']

/-- A string built at run time: a heap object, never a compile-time constant. -/
@[noinline] def mkStr : R String := do
  let big ← rnd 16
  let len ← if big == 0 then rnd 600 else rnd 24
  let mut s := ""
  for _ in [0:len] do
    s := s.push alphabet[(← rnd alphabet.size)]!
  return s

@[noinline] def strSum (s : String) : Nat := s.foldl (fun n c => n * 31 + c.toNat) 7 % 1000000007

structure Stats where
  writes : Nat := 0
  sharedWrites : Nat := 0
  bad : Nat := 0

/-- One run: random initial contents and capacity, then `steps` writes through both versions. -/
@[noinline] def oneRun (steps : Nat) (st : Stats) : R Stats := do
  let n0 ← rnd 40
  let slack ← rnd 3
  let extra ← match slack with
    | 0 => pure 0
    | 1 => rnd 8
    | _ => pure 4096
  let mut impl := ByteArray.emptyWithCapacity (n0 + extra)
  let mut spec := ByteArray.emptyWithCapacity (n0 + extra)
  for _ in [0:n0] do
    let v ← rnd 256
    impl := impl.push v.toUInt8
    spec := spec.push v.toUInt8
  let mut st := st
  -- other references to earlier arrays: while they live, the next write sees a shared array
  let mut held : Array (ByteArray × ByteArray) := #[]
  for _ in [0:steps] do
    let share ← rnd 4
    if share == 0 then
      held := held.push (impl, spec)
      st := { st with sharedWrites := st.sharedWrites + 1 }
    if share == 1 then held := #[]
    let kind ← rnd 4
    if kind == 0 then
      let x := ((← rnd 65536) * 65536 + (← rnd 65536)).toUInt32
      impl := pushU32 impl x
      spec := pushU32Spec spec x
    else
      let s ← mkStr
      let h0 := strSum s
      -- sometimes the string is held twice (reference count 2)
      let twin := if kind == 3 then some s else none
      impl := appendUtf8 impl s
      if kind == 2 then impl := appendUtf8 impl s
      spec := appendUtf8Spec spec s
      if kind == 2 then spec := appendUtf8Spec spec s
      -- the string is still ours after the calls
      if strSum s != h0 then st := { st with bad := st.bad + 1 }
      if let some t := twin then
        if strSum t != h0 then st := { st with bad := st.bad + 1 }
    st := { st with writes := st.writes + 1 }
    if impl.data != spec.data then st := { st with bad := st.bad + 1 }
  -- shared arrays were not written in place
  for (a, b) in held do
    if a.data != b.data then st := { st with bad := st.bad + 1 }
  return st

@[noinline] def manyRuns (seed : UInt64) (runs steps : Nat) : Stats := Id.run do
  let mut g : Rng := ⟨seed⟩
  let mut st : Stats := {}
  for _ in [0:runs] do
    let (st', g') := (oneRun steps st).run g
    st := st'; g := g'
  return st

/-- Writes to objects several threads hold (their reference counts are the atomic kind, so the
C never sees them as exclusive): one array and one heap string shared by all tasks. -/
@[noinline] def sharedRuns (seed : UInt64) (n : Nat) (arr : ByteArray) (str : String) : Stats := Id.run do
  let mut g : Rng := ⟨seed⟩
  let mut st : Stats := {}
  let h0 := strSum str
  for _ in [0:n] do
    let (xh, g0) := (rnd 65536).run g
    let (xl, g1) := (rnd 65536).run g0
    let x := xh * 65536 + xl
    let (s, g2) := mkStr.run g1
    g := g2
    let a1 := appendUtf8 (pushU32 arr x.toUInt32) s
    let b1 := appendUtf8Spec (pushU32Spec arr x.toUInt32) s
    let a2 := appendUtf8 arr str
    let b2 := appendUtf8Spec arr str
    let a3 := appendUtf8 (ByteArray.emptyWithCapacity 0) str
    if a1.data != b1.data || a2.data != b2.data || a3.data != str.toUTF8.data || strSum str != h0 then
      st := { st with bad := st.bad + 1 }
    st := { st with writes := st.writes + 3, sharedWrites := st.sharedWrites + 3 }
  return st

/-- Slow-path appends of a 4 KiB heap string, results dropped: resident memory stays flat unless
a reference is leaked. -/
@[noinline] def leakLoop (n : Nat) : IO Nat := do
  let mut acc := 0
  for i in [0:n] do
    let s := String.ofList (List.replicate 4096 (Char.ofNat (97 + i % 26)))
    let small := ByteArray.emptyWithCapacity 8
    let b := appendUtf8 small s
    acc := acc + b.size + s.length
  return acc

def main (args : List String) : IO UInt32 := do
  match args with
  | ["leak", n] =>
    let acc ← leakLoop n.toNat!
    IO.println s!"leak loop: {n} slow-path appends of 4096 bytes, checksum {acc}"
    return 0
  | _ =>
    let runs := (args.head? >>= String.toNat?).getD 20000
    let steps := 30
    let st := manyRuns 12345 runs steps
    IO.println s!"one thread: {runs} runs, {st.writes} writes ({st.sharedWrites} on a shared array), {st.bad} mismatches"
    let arr := (List.range 37).foldl (fun b i => b.push i.toUInt8) (ByteArray.emptyWithCapacity 4096)
    let str := String.ofList ((List.range 300).map fun i => Char.ofNat (0x4e00 + i))
    let tasks ← (List.range 8).mapM fun t =>
      IO.asTask (prio := .dedicated) do
        let a := manyRuns (1000 + t.toUInt64) (runs / 8) steps
        let b := sharedRuns (2000 + t.toUInt64) (runs / 2) arr str
        return (a, b)
    let mut bad := st.bad
    let mut w := 0; let mut sw := 0
    for t in tasks do
      match t.get with
      | .ok (a, b) => bad := bad + a.bad + b.bad; w := w + a.writes + b.writes; sw := sw + a.sharedWrites + b.sharedWrites
      | .error e => IO.println s!"task failed: {e}"; bad := bad + 1
    IO.println s!"8 threads: {w} writes ({sw} on a shared array or a shared string), total mismatches {bad}"
    IO.println (if bad == 0 then "PASS" else "FAIL")
    return (if bad == 0 then 0 else 1)
