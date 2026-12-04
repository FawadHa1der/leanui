module
public import Std.Http
public import Std.Sync
public import Std.Async.Signal
public import LeanUI.Server.Http
/-!
# Running a server on `Std.Http`

The adapter between LeanUI's transport-independent `Req`/`Res` and Lean 4.34's HTTP/1.1 server:
it reads the request body (up to `maxBody`; larger requests get `413`), runs the route, converts
the response, and logs one line per request. `serve` binds, prints the URL, and shuts down on
`SIGINT`/`SIGTERM`: it runs `onShutdown` (which is where sessions are closed: their threads would
otherwise keep the process alive), stops accepting connections and waits for the open ones to
close, for `shutdownMs` at most. Until the signal it waits on a condition variable of its own
(`blockOn`), where the server's tasks do not wake it.
-/
public section
namespace LeanUI.Server
open Std.Async

structure Config where
  /-- Address to bind (`127.0.0.1`, `0.0.0.0`, `localhost`). -/
  host : String := "127.0.0.1"
  /-- `0` picks a free port (`listen` reports it). -/
  port : UInt16 := 8080
  /-- Largest request body accepted. -/
  maxBody : Nat := 1 <<< 20
  /-- Log every request (`false`: only errors). -/
  log : Bool := true
  /-- Also log `POST`s to the session endpoint (one per event; off by default). -/
  logSessions : Bool := false
  /-- Prefix of the session endpoint (for `logSessions`). -/
  endpoint : String := "/leanui"
  /-- After `SIGINT`/`SIGTERM`: how many milliseconds `serve` waits for the open connections to
  close before it ends the process with status 1 (what `Std.Http` closes, it closes at once). -/
  shutdownMs : Nat := 2000
  /-- The `Std.Http` settings. Keep-alive connections serve many events each. Its own `Date`
  header is off: `toResponse` sets one (see `httpDate`). -/
  http : Std.Http.Config := { maxRequests := 100000, serverName := some (.mk "LeanUI"), generateDate := false }

/-- The bind address. -/
def Config.address (c : Config) : Except String Std.Net.SocketAddress := do
  let h := if c.host == "localhost" then "127.0.0.1" else c.host
  match Std.Net.IPv4Addr.ofString h with
  | some a => return .v4 ⟨a, c.port⟩
  | none =>
    match Std.Net.IPv6Addr.ofString h with
    | some a => return .v6 ⟨a, c.port⟩
    | none => throw s!"not an IP address: {c.host}"

/-- A `Std.Http` request as a `Req` (reads the body). -/
def toReq (r : Std.Http.Request Std.Http.Body.Stream) (maxBody : Nat) : ContextAsync (Except Nat Req) := do
  let target := match r.line.uri with
    | .originForm p q => toString p ++ Std.Http.URI.Query.formatOption q
    | .absoluteForm u => toString u.path ++ Std.Http.URI.Query.formatOption u.query
    | t => toString t
  let target := if target.isEmpty || !target.startsWith "/" then "/" ++ target else target
  let headers := r.line.headers.fold (init := #[]) fun acc n v => acc.push (n.value, v.value)
  let method := toString r.line.method
  let hasBody := !(method == "GET" || method == "HEAD" || method == "OPTIONS")
  let body ← if hasBody then
      try
        let b : ByteArray ← r.body.readAll (maximumSize := some maxBody.toUInt64)
        pure (some b)
      catch _ => pure none
    else pure (some .empty)
  match body with
  | none => return .error 413
  | some body =>
    let remote := match r.extensions.get Std.Http.Server.RemoteAddr with
      | some a => toString a.addr
      | none => ""
    return .ok { Req.ofTarget method target headers body with remote }

/-- The current time as an HTTP `Date` value. `Std.Http`'s own `Date` header looks "UTC" up in
the time zone database, which minimal images (`ubuntu:24.04`, distroless) do not have: there the
lookup throws and every connection closes without a response. Fixed UTC rules need no database;
the RFC 822 form then ends in `+0000`, which HTTP writes `GMT` (RFC 9110's IMF-fixdate). -/
def httpDate : IO String := do
  let d := Std.Time.DateTime.ofTimestamp (← Std.Time.Timestamp.now) Std.Time.TimeZone.ZoneRules.UTC
  return d.toRFC822String.replace " +0000" " GMT"

/-- A `Res` as a `Std.Http` response, with a `Date` header unless `res` has one. Invalid header
names or values are dropped (and logged). -/
def toResponse (res : Res) : Async (Std.Http.Response Std.Http.Body.Full) := do
  let status := (Std.Http.Status.ofCode none res.status.toUInt16).getD .internalServerError
  let mut b := Std.Http.Response.withStatus status
  if !res.headers.any (·.1.toLower == "date") then
    if let some b' := b.header? "date" (← httpDate) then b := b'
  for (k, v) in res.headers do
    match b.header? k v with
    | some b' => b := b'
    | none => IO.eprintln s!"[leanui] dropped invalid header {k.quote}: {v.quote}"
  b.fromBytes res.body

def fmtBytes (n : Nat) : String :=
  if n < 10000 then s!"{n}B" else if n < 10000000 then s!"{n / 1000}kB" else s!"{n / 1000000}MB"

def fmtMs (ns : Nat) : String :=
  let us := ns / 1000
  s!"{us / 1000}.{toString (1000 + us % 1000) |>.drop 1}ms"

/-- The `Std.Http` handler for a route. -/
structure Handler where
  route : Route
  cfg : Config

instance : Std.Http.Server.Handler Handler where
  ResponseBody := Std.Http.Body.Full
  onRequest h r := do
    let t0 ← IO.monoNanosNow
    let res ← match ← toReq r h.cfg.maxBody with
      | .error code => pure (Res.text "request body too large" code)
      | .ok req => do
        let res ← (h.route.handle req : Async Res)
        if h.cfg.log && (h.cfg.logSessions || !(req.method == "POST" && req.path.startsWith h.cfg.endpoint)) then
          let dt := (← IO.monoNanosNow) - t0
          IO.println s!"[leanui] {req.method} {req.target} {res.status} {fmtMs dt} {fmtBytes res.body.size}"
        pure res
    toResponse res
  onFailure _ e := IO.eprintln s!"[leanui] connection error: {e}"

/-- Bind and start serving `route`; returns the running server (its `localAddr` has the actual
port when `cfg.port` is `0`). -/
def listen (cfg : Config) (route : Route) : Async Std.Http.Server := do
  match cfg.address with
  | .error e => throw (IO.userError e)
  | .ok addr => Std.Http.Server.serve addr { route, cfg : Handler } cfg.http

/-- The port a running server is bound to. -/
def boundPort (s : Std.Http.Server) : Option UInt16 :=
  s.localAddr.map fun
    | .v4 a => a.port
    | .v6 a => a.port

/-- Run `x` and wait for its result, as `Async.block` does, but on a condition variable of the
calling thread's own.

`Async.block` waits in `Task.get`, that is on the task manager's one condition variable, which is
notified whenever any task in the process ends (the runtime property that also shaped `Mailbox`).
A thread that waits there while a server runs is woken by the tasks of every request, 22 times
per request, and each time takes the task manager's mutex from the threads that serve the
request: 0.3 of the server's CPU time on a 4-vCPU machine (`docs/SERVER.md`, "CPU per request").
Here it is woken once, by the result. The task manager does not know that the thread is blocked,
so call this from the main thread or a dedicated one, not from a task of the thread pool. -/
def blockOn (x : Async α) : IO α := do
  let result ← Std.Mutex.new (none : Option (Except IO.Error α))
  let ready ← Std.Condvar.new
  BaseIO.chainTask (← x.asTask) fun r => do
    result.atomically (set (some r))
    ready.notifyAll
  let r ← result.atomicallyOnce ready (return (← get).isSome) get
  IO.ofExcept (r.getD (.error (.userError "blockOn: woken without a result")))

/-- Serve `route` until `SIGINT` or `SIGTERM`; then run `onShutdown` (close sessions, stop
background tasks), stop accepting connections and tell `Std.Http` to close the open ones. Blocks
the calling thread until they have closed (it waits for the signal as `blockOn` does: call it from
the main thread or a dedicated one).

This is not a drain: `Std.Http` closes an idle connection at once, and a request in flight gets
`503` with `Connection: close`, a reset, or a response cut off after its head.

The wait for the connections is bounded: if one is still open `cfg.shutdownMs` after `onShutdown`,
`serve` does not return but ends the process with status 1 (`IO.Process.exit`), after a line on
stderr. That is because Lean 4.34's `Std.Http` does not always close a connection:

* Its connection loop never ends when it sees the shutdown between the head and the body of a
  response on a connection whose next request it has already read (a client that sends requests
  without waiting for the answers). `H1.Machine.closeWithError` closes the writer and leaves
  keep-alive on, so the reader waits for ever to parse the request it holds, and the loop, with
  nothing left to wait for, steps the machine again and again on a thread of the task pool.
* A response that is being written to a client that does not read keeps its connection until the
  client reads or leaves: the loop waits for the write to end before it looks at the shutdown.

Lean 4.36 has the same code in both places; in Lean 4.37.0-rc1 `closeWithError` turns keep-alive
off and writes have a timeout (read in the sources, not run).

The calling thread looks for the end itself, every millisecond: each connection in that loop holds
a thread of the task pool and they can hold them all (there are as many as CPUs), so nothing that
runs as a task can be relied on to end the process. Returning would not end it either: a Lean
process waits for the pool's threads when `main` returns. -/
def serve (cfg : Config) (route : Route) (onShutdown : IO Unit := pure ()) (banner := true) : IO Unit := do
  let (srv, name) ← blockOn do
    let srv ← listen cfg route
    let port := (boundPort srv).getD cfg.port
    if banner then
      IO.println s!"[leanui] listening on http://{cfg.host}:{port}/"
      -- flushed: through a pipe it would stay in a buffer, and with `port := 0` a parent reads the port here
      (← IO.getStdout).flush
    let first ← IO.Promise.new
    for (sig, name) in [(Signal.sigint, "SIGINT"), (.sigterm, "SIGTERM")] do
      let t ← (← Signal.Waiter.mk sig false).wait
      background do
        let _ ← await t
        first.resolve name
    return (srv, ← await first)
  IO.println s!"[leanui] {name}: shutting down"
  onShutdown
  let closed ← (srv.shutdown *> srv.waitShutdown).asTask
  let deadline := (← IO.monoMsNow) + cfg.shutdownMs
  while !(← IO.hasFinished closed) do
    if (← IO.monoMsNow) ≥ deadline then
      IO.eprintln s!"[leanui] a connection is still open {cfg.shutdownMs} ms after {name}: ending the process"
      IO.Process.exit 1
    IO.sleep 1
  IO.ofExcept closed.get

end LeanUI.Server
