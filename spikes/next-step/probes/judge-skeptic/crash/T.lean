@[noinline] def f (s : String) : ByteArray × String := (s.toUTF8, s)
@[noinline] def g (s : String) : ByteArray := s.toUTF8
@[noinline] def h (s : String) : ByteArray × String := (s.toByteArray, s)
