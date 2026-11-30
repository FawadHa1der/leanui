import Lean
import LeanUI
import LeanUI.Router
import LeanUI.Json
import LeanUI.Testing.Harness
/-!
Probe: an interpreted, state-preserving hot reload for a LeanUI program.

  leanui-dev <file.lean> <Program constant> <search path>...

It elaborates the file in-process (imports loaded once), evaluates the `Program` with Lean's IR
interpreter (LeanUI itself is compiled into this binary), mounts it into the DOM model, and then,
on each line read from stdin:
  e <attr>=<value> <event> [payload]   fire an event
  r                                    re-read the file, re-elaborate, swap `update`/`view` in place
                                       (model, tree and listener tables are kept; the new view is diffed against the old)
  p                                    print the DOM
-/
open Lean Elab LeanUI LeanUI.Testing

abbrev AnyProgram := Program NonScalar NonScalar
abbrev AnyState := State NonScalar NonScalar

structure Loaded where
  env : Environment
  prog : AnyProgram

structure Timing where
  headerMs : Nat := 0
  elabMs : Nat := 0
  evalMs : Nat := 0

/-- Imports are processed once per distinct header text. -/
structure HeaderCache where
  key : String
  env : Environment
  parserState : Parser.ModuleParserState

/-- Modules of the app itself are not compiled into this binary, so their IR must be loaded for the
interpreter: import them as `import all` does (allowed inside one package). Framework modules
(`LeanUI.*`) are native code here. -/
def devImports (imports : Array Import) : Array Import :=
  imports.map fun i => if [`LeanUI, `Init, `Std, `Lean].any (·.isPrefixOf i.module) then i else { i with importAll := true }

unsafe def load (file : System.FilePath) (constName : Name) (cache : IO.Ref (Option HeaderCache)) : IO (Loaded × Timing) := do
  let src ← IO.FS.readFile file
  let inputCtx := Parser.mkInputContext src file.toString
  let t0 ← IO.monoMsNow
  let (header, parserState, messages) ← Parser.parseHeader inputCtx
  let headerText := toString (repr header.raw)
  let (env0, parserState) ← match ← cache.get with
    | some c => if c.key == headerText then pure (c.env, c.parserState) else
        let (env, msgs) ← processHeaderCore (HeaderSyntax.startPos header) (devImports (HeaderSyntax.imports header)) (HeaderSyntax.isModule header) {} messages inputCtx (mainModule := `DevApp) (headerStx? := header)
        if msgs.hasErrors then throw (IO.userError (← msgs.toList.mapM (·.toString)).toString)
        cache.set (some ⟨headerText, env, parserState⟩); pure (env, parserState)
    | none =>
        let (env, msgs) ← processHeaderCore (HeaderSyntax.startPos header) (devImports (HeaderSyntax.imports header)) (HeaderSyntax.isModule header) {} messages inputCtx (mainModule := `DevApp) (headerStx? := header)
        if msgs.hasErrors then throw (IO.userError (← msgs.toList.mapM (·.toString)).toString)
        cache.set (some ⟨headerText, env, parserState⟩); pure (env, parserState)
  let t1 ← IO.monoMsNow
  let s ← IO.processCommands inputCtx parserState (Command.mkState env0 {} {})
  let env := s.commandState.env
  let msgs := s.commandState.messages
  if msgs.hasErrors then
    let txt ← msgs.toList.filterMapM fun m => do if m.severity == .error then return some (← m.toString) else return none
    throw (IO.userError ("\n".intercalate txt))
  let t2 ← IO.monoMsNow
  let prog ← IO.ofExcept (env.evalConst AnyProgram {} constName (checkMeta := false))
  let t3 ← IO.monoMsNow
  return ({ env, prog }, { headerMs := t1 - t0, elabMs := t2 - t1, evalMs := t3 - t2 })

/-- Flush the state's command buffer into the DOM model; returns bytes sent. -/
def flush (dom : IO.Ref Dom) (st : AnyState) : IO (AnyState × Nat) := do
  let n := st.diff.buf.ops.size + st.diff.buf.strs.size
  if !st.diff.buf.isEmpty then dom.modify (·.apply st.diff.buf.ops st.diff.buf.strs)
  return ({ st with diff := { st.diff with buf := st.diff.buf.reset } }, n)

def findNode (d : Dom) (root : UInt32) (name value : String) : Option UInt32 :=
  (d.reachable root).find? fun h => (d.get h).attrs.any (· == (name, value))

partial def slotOf (d : Dom) (h : UInt32) (event : String) : Option UInt32 :=
  match (d.get h).listeners.find? (·.1 == event) with
  | some (_, slot, _, _) => some slot
  | none => (d.get h).parent.bind fun p => slotOf d p event

unsafe def main (args : List String) : IO UInt32 := do
  let file :: const :: sp := args | IO.eprintln "usage: leanui-dev <file> <const> <search path>..."; return 2
  initSearchPath (← findSysroot) (sp.map System.FilePath.mk)
  enableInitializersExecution
  let cache ← IO.mkRef none
  let dom ← IO.mkRef ({} : Dom)
  let t ← IO.monoMsNow
  let (l, tm) ← load file const.toName cache
  let mut prog := l.prog
  let mut envs := #[l.env]     -- keep every environment alive: old closures may still be in the tree
  let (st0, n) ← flush dom (initState prog "" "#app" false)
  let mut st := st0
  IO.println s!"mounted: imports {tm.headerMs} ms, elaborate {tm.elabMs} ms, eval {tm.evalMs} ms, total {(← IO.monoMsNow) - t} ms, {n} bytes of commands"
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  repeat
    stdout.flush
    let line := (← stdin.getLine).trimAscii.toString
    if line.isEmpty then break
    match line.splitOn " " with
    | ["p"] =>
      let d ← dom.get
      IO.println (d.canon ((d.rootOf "#app").getD 0))
    | "e" :: target :: event :: rest =>
      let d ← dom.get
      let [name, value] := target.splitOn "=" | IO.println "bad target"
      let some h := findNode d ((d.rootOf "#app").getD 0) name value | IO.println s!"no node {target}"
      let some slot := slotOf d h event | IO.println s!"no {event} listener"
      let t ← IO.monoNanosNow
      match (handlerOf st.diff slot).bind (·.decode (" ".intercalate rest)) with
      | some m =>
        let (st', n) ← flush dom ((stepMsgs prog #[m]).run st).2
        st := st'
        IO.println s!"event {event} on {target}: {((← IO.monoNanosNow) - t) / 1000} µs (interpreted update+view, compiled diff), {n} bytes"
      | none => IO.println "handler ignored the event"
    | ["r"] =>
      let t ← IO.monoMsNow
      try
        let (l, tm) ← load file const.toName cache
        prog := l.prog; envs := envs.push l.env
        -- no messages: re-render the kept model with the new view, diff against the old tree, re-sync subscriptions
        let t1 ← IO.monoNanosNow
        let (st', n) ← flush dom ((stepMsgs prog #[]).run st).2
        st := st'
        IO.println s!"reloaded: imports {tm.headerMs} ms, elaborate {tm.elabMs} ms, eval {tm.evalMs} ms, view+diff {((← IO.monoNanosNow) - t1) / 1000} µs, total {(← IO.monoMsNow) - t} ms, {n} bytes of commands"
      catch e => IO.println s!"reload failed (old program kept): {(toString e).replace "\n" " ⏎ "}"
    | _ => IO.println "?"
  return 0
