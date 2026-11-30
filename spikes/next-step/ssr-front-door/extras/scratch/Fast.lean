def badAttrByte (b : UInt8) : Bool :=
  b ≤ 62 && (b == 32 || b == 10 || b == 9 || b == 12 || b == 13 || b == 47 || b == 62 || b == 61 || b == 0 || b == 34 || b == 39 || b == 60)

def noBadByte (s : String) (i : Nat) : Bool :=
  if h : i < s.utf8ByteSize then
    if badAttrByte (s.getUTF8Byte ⟨i⟩ (by simpa [String.Pos.Raw.lt_iff] using h)) then false else noBadByte s (i + 1)
  else true
termination_by s.utf8ByteSize - i

#eval noBadByte "class" 0
#eval noBadByte "a><img" 0
