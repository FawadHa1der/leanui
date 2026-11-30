import Lean
import Lean.Replay
open Lean

/-! Judge probe, part 2: replay the plugin module's own declarations through the kernel, starting
from the environment of its imports (what lean4checker does). -/
unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot) [System.FilePath.mk "/home/user/leanui/.lake/build/lib/lean", System.FilePath.mk "."]
  let mod : Name := `G3
  let mFile ← findOLean mod
  let (data, region) ← readModuleData mFile
  let base ← importModules data.imports {} 0
  let mut newConstants : Std.HashMap Name ConstantInfo := {}
  for name in data.constNames, ci in data.constants do
    newConstants := newConstants.insert name ci
  try
    discard <| base.replay newConstants
    IO.println s!"replay: all {newConstants.size} constants of G3 accepted by the kernel"
    region.free
    return 0
  catch e =>
    IO.println s!"replay: REJECTED by the kernel: {e}"
    return 1
