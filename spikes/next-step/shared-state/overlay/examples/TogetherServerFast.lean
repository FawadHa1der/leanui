module
public import LeanUI.Server
public import LeanUI.Sync
public import LeanUI.Proofs.SyncFast
public import Together
/-!
# `leanui-together-fast` (spike): `leanui-together` with the sequencer that scales

The log is an array and the per-client counters a hash map (`LeanUI.Sync.FastServer`), proved to
behave exactly as the model (`refines_submits`, `refines_slice`). Everything else is the same.

# (the original header:) the sequencer for the Together page

    leanui-together [--port 5380] [--host 127.0.0.1] [--dist dist]

* `POST /together/join`: a fresh client id (a counter: no two tabs ever share one) and the epoch.
* `POST /together/sync`: "my pending ops; the log from `start`" (`LeanUI.Sync.Proto`). The room is
  one `IO.Ref`; a request is one atomic `modifyGet` that folds the proved `Server.submit` over the
  ops: that is the single writer. The sequencer does not run the app: messages are opaque strings.
* `GET /together/log`, `GET /together/state`: the log, and its replay by the natively compiled
  `Seats.step` (for the tests; `state` is the only route that knows the app).
* everything else: the page (`dist/together`).

In memory: a restart loses the log. Replies carry a random `epoch` so a tab can tell.
-/
public section
open LeanUI LeanUI.Server Std.Async

namespace TogetherServerFast

structure Room where
  server : Sync.FastServer String := {}
  clients : Nat := 0

/-- The log is bounded (the room stops accepting ops), and so is one reply. -/
def maxLog := 200000
def maxReply := 5000

def routes (dist : System.FilePath) (room : IO.Ref Room) (changed : IO.Ref (IO.Promise Unit)) (epoch : Nat) : Route :=
  Route.first [
    Route.get "/" fun _ => return Res.redirect "/together/",
    Route.under "/together" <| Route.first [
      Route.post "/join" fun _ => do
        let cid ← room.modifyGet fun r => (r.clients + 1, { r with clients := r.clients + 1 })
        return Res.text s!"{cid} {epoch}",
      Route.post "/sync" fun req => do
        let some body := req.bodyText? | return Res.badRequest "not UTF-8"
        let some q := Sync.Proto.decodeRequest body | return Res.badRequest "malformed request"
        -- `?wait=ms`: if there is nothing new, answer when the log grows or after `ms` (long poll)
        let wait := min 30000 (((req.param? "wait").bind (·.toNat?)).getD 0)
        let (reply, grew) ← room.modifyGet fun r =>
          if q.epoch != epoch || q.client == 0 || q.client > r.clients then ((none, false), r)
          else
            let sv := if r.server.log.size + q.ops.length > maxLog then r.server
                      else q.ops.foldl Sync.FastServer.submit r.server
            ((some (sv.slice q.start maxReply), sv.log.size > r.server.log.size), { r with server := sv })
        -- wake the waiting requests: after the log changed, so a waiter that took the promise
        -- before this point and looks at the log after it sees the change either way
        if grew then (← changed.swap (← IO.Promise.new)).resolve ()
        match reply with
        | none => return Res.text "unknown epoch or client" 409
        | some ops =>
          if ops.isEmpty && wait > 0 then
            let p ← changed.get
            if ((← room.get).server.slice q.start 1).isEmpty then
              Async.race (do let _ ← await p; pure ()) (sleep (Std.Time.Millisecond.Offset.ofNat wait))
            return Res.text (Sync.Proto.encodeReply epoch q.start ((← room.get).server.slice q.start maxReply))
          else return Res.text (Sync.Proto.encodeReply epoch q.start ops),
      Route.get "/log" fun _ => do
        return Res.text (Sync.Proto.encodeReply epoch 0 (← room.get).server.log.toList),
      Route.get "/state" fun _ => do
        let log := (← room.get).server.log.toList
        return Res.text (Together.Seats.wire.run Together.Seats.wire.init (Sync.msgs log)).render,
      Static.route { root := dist / "together" }]]

partial def parseArgs : List String → (UInt16 × String × System.FilePath) → Except String (UInt16 × String × System.FilePath)
  | [], o => .ok o
  | "--port" :: p :: rest, (_, h, d) => match p.toNat? with
    | some n => parseArgs rest (n.toUInt16, h, d)
    | none => .error s!"bad port {p}"
  | "--host" :: h :: rest, (p, _, d) => parseArgs rest (p, h, d)
  | "--dist" :: d :: rest, (p, h, _) => parseArgs rest (p, h, d)
  | a :: _, _ => .error s!"unknown argument {a}"

/-- `--replay`: a log (as `GET /together/log` prints it) on stdin; the sheet it replays to, by the
natively compiled `Seats.step`. For checking another sequencer's log against what browsers show. -/
def replay : IO UInt32 := do
  let text ← (← IO.getStdin).readToEnd
  match Sync.Proto.decodeReply text with
  | some rep =>
    IO.print (Together.Seats.wire.run Together.Seats.wire.init (Sync.msgs rep.ops)).render
    return 0
  | none => IO.eprintln "leanui-together: malformed log"; return 1

def main (args : List String) : IO UInt32 := do
  if args == ["--replay"] then return ← replay
  let (port, host, dist) ← match parseArgs args (5380, "127.0.0.1", "dist") with
    | .ok o => pure o
    | .error e => IO.eprintln s!"leanui-together: {e}"; return 2
  let epoch ← IO.rand 1 1000000000
  let room ← IO.mkRef ({} : Room)
  let changed ← IO.mkRef (← IO.Promise.new)
  serve { port, host, log := false, maxBody := 1 <<< 16 } (routes dist room changed epoch)
  return 0

end TogetherServerFast

def main (args : List String) : IO UInt32 := TogetherServerFast.main args
