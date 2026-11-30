@[export t_append_slow, noinline]
def appendSlow (b : ByteArray) (s : String) : ByteArray := b ++ s.toUTF8

@[export t_push_slow, noinline]
def pushSlow (b : ByteArray) (x : UInt32) : ByteArray :=
  b |>.push x.toUInt8 |>.push (x >>> 8).toUInt8 |>.push (x >>> 16).toUInt8 |>.push (x >>> 24).toUInt8
