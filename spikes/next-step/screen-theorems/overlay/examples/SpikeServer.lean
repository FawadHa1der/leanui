module
public import LeanUI.Server
public import Roster
/-!
Spike only: the Roster program server-rendered and driven by a native session (no wasm), so that
tests/browser/roster.mjs can run against a build made without the wasm toolchain.
-/
public section
open LeanUI LeanUI.Server

def readyScript : String :=
  "<script>setInterval(function(){if(window.__leanui&&window.__leanui.stats&&window.__leanui.stats.flushes>=1)window.__ready=1},20)</script>"

def main (args : List String) : IO UInt32 := do
  let port := (args.head?.bind (·.toNat?)).getD 5399
  let sessions ← Sessions.new {}
  let stopReaper ← sessions.startReaper
  let site : Site := { title := "spike", head := readyScript, defaultMode := .server }
  serve { port := port.toUInt16, host := "127.0.0.1", log := false } (Route.first [
      Static.file "/leanui.js" "runtime/leanui.js",
      Route.under "/roster" (program "roster" Roster.program site sessions),
      sessions.route "/leanui"])
    (onShutdown := do stopReaper; sessions.closeAll)
  return 0
