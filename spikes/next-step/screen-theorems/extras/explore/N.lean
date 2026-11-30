#check @Nat.repr_inj
#check @Nat.toString_inj
example (a b : Nat) (h : toString a = toString b) : a = b := by simpa using h
