module
public import LeanUI.App
public import LeanUI.Sync
public import LeanUI.Sync.Proto
/-!
# A shared app as a `Program`

`Shared` is what an app with shared state writes: the shared machine and its codec, the state
that stays in the tab, how a UI message changes that state and which shared messages it sends,
and the view of (local state, shared state, connection status). `Shared.program` turns it into an
ordinary `Program`. The program owns the `Sync.Client`, the round trips (`Cmd.fetch` to `join`,
`sync` and `wait`, relative to the page) and the timer (`Sub.every`), so the app has no
networking in it. These are commands and a subscription every `Program` can use: the JavaScript
runtime and the patch protocol know nothing about shared state.

**Round trips** (`LeanUI.Sync.Proto`). A tab first asks `join` for its id, the secret that goes
with it, and the epoch of the log. Every later request carries all three, and does both
directions: "my pending messages; the log from where I am". There are two transports, chosen by
the page's flags:

* long poll, the default: the tab keeps one request open (`wait`), which the server answers when
  the log grows or after a time of its choosing, and it sends its own messages with a second
  request (`sync`) as soon as there are any. Replies may then overlap and arrive in any order,
  which `Client.receive` takes;
* plain polling, with the flags `"poll"`: one `sync` request at every tick of the timer
  (`pollMs`), and one at once for a shared message of the tab's user.

Long poll keeps a connection busy per tab. A browser opens only about six connections to one
host over HTTP/1.1, and all tabs of one browser profile share them. So on such a server, with six
long-poll tabs of one profile a tab's own request has to wait for another tab's waiting request
to end (up to the server's waiting time, five seconds by default), and from the eighth on a new
tab may not load at all while the others stay open (`docs/SYNC.md` has the measurements). Plain
polling does not have that limit, and neither should a server that speaks HTTP/2 to the browser
(not measured).

**No request in a loop.** A request follows a `sync` or `wait` reply at once only if that reply
carried log entries, or if it was the waiting request and the timer has ticked since it was
issued (so the server did hold it). Otherwise the next request waits for a tick of the timer or
for the user: a shared message is sent at once, and the offline switch and the input that resumes
a paused tab start what should be in flight. A UI message that stays in the tab starts no
request. So a server that answers at once with nothing, or with an error, is asked again at the
pace of the timer, and once more for each of those inputs.

**A request with no answer is given up.** The tab counts the timer ticks since it issued a
request. One that has had neither a response nor an error for `giveUpMs` no longer counts as in
flight: the tab counts a failed request and asks again, so a connection that hangs cannot stall
it for good. A server must therefore hold a waiting request for less than `giveUpMs`. If the
answer still arrives, it is taken like any other reply, and `Client.receive` uses only what is
new in it. The request itself is not aborted (there is no command for that): the browser keeps
its connection until the browser ends it.

**Idle tabs stop asking.** After `idleMs` without input from its user (counted in timer ticks) a
tab is paused: it issues no request and stops its timer, and the waiting request, when it comes
back, is not issued again. The next input (any UI message, or the offline switch) resumes it.

**The queue of unconfirmed messages is bounded.** A tab keeps at most `maxPending` of them. While
the queue is full, shared messages are not queued (`Status.full`, for a view to show and to
disable its controls); there is room again as soon as the log confirms some. A message longer
than `Proto.maxMsgBytes` is never queued: it could not be sent. The shared messages of one UI
message are taken one by one, so at the bound only the first ones are queued, and one that is too
long is left out alone.

**Lost.** When the server answers that the tab's epoch is over (the server was restarted, or the
room started over at one of its limits), the tab stops for good and says so (`Status.lost`): its
user has to reload, which joins the new log as a new tab.

**Proved** (`LeanUI.Proofs.SyncApp`): after every list of this program's messages, which are UI
events, ticks and responses of any status and any body, the shared state the program shows is the
machine run from `init` over some list of (sender, string) entries. So a rule the app has proved
for every such list holds on what the program shows, whatever the server and the network do. And
the queue never holds more than `maxPending` messages.

**Not proved**: that the round trips do their job (that a pending message reaches the log, that a
tab catches up, that the tab gives a request up, stops and resumes as described).
`tests/Sync.lean` runs this program against the room, through a network with faults, and checks
that on simulated runs.
-/
@[expose] public section
namespace LeanUI.Sync

/-- Plain polling: the time between two requests, in milliseconds. -/
def pollMs : Nat := 300
/-- Long poll: the timer that issues a request again after a failure or an answer with nothing
new, in milliseconds. -/
def retryMs : Nat := 2000
/-- How long a tab keeps asking without input from its user, in milliseconds. -/
def idleMs : Nat := 180000
/-- How long a tab waits for the answer to a request before it gives the request up, in
milliseconds. A server must hold a waiting request for less than this (`Limits.waitMs` is five
seconds by default). -/
def giveUpMs : Nat := 30000
/-- How many unconfirmed messages a tab keeps at most. -/
def maxPending : Nat := 500

/-- What a view may show about the connection. -/
structure Status where
  /-- This tab's id, once the server has given it one. -/
  id : Option Nat
  /-- The offline switch (`Msg.online`). -/
  online : Bool
  /-- The log this tab replayed is gone: the server was restarted, or the room started over at
  one of its limits. The tab has stopped asking; a reload joins the new log, as a new tab. -/
  lost : Bool
  /-- No input for `idleMs`: the tab has stopped asking, until the next input. -/
  paused : Bool
  /-- Log entries received. -/
  seen : Nat
  /-- Own messages that are not confirmed yet. -/
  pending : Nat
  /-- The queue of unconfirmed messages is full (`maxPending`): shared messages are not queued
  until the log confirms some. -/
  full : Bool
  /-- Replies applied. -/
  syncs : Nat
  /-- Replies that brought other tabs' entries while this tab had messages pending: what was
  still pending afterwards was replayed on top of them. -/
  replays : Nat
  /-- Requests that failed, whose reply could not be read, or that were given up. -/
  errors : Nat

/-- The messages of a shared app's `Program`. -/
inductive Msg (ι : Type) where
  /-- A message of the app's own UI. -/
  | ui (m : ι)
  /-- The offline switch: while it is off the tab sends nothing, and drops the sync replies that
  still arrive. -/
  | online (b : Bool)
  | tick
  /-- The reply to `join`. -/
  | joined (r : Response)
  /-- The reply to a `sync` request. -/
  | synced (r : Response)
  /-- The reply to the waiting request (long poll). -/
  | polled (r : Response)

/-- An app with shared state: `σ` is the shared state and `μ` its messages, `L` the state that
stays in the tab, `ι` the messages of the app's UI. -/
structure Shared (σ μ L ι : Type) where
  machine : Machine σ μ
  codec : Codec μ
  /-- The tab's own state at start, from the page's flags. -/
  initLocal : String → L
  /-- A UI message: the new local state, and the shared messages to send (none: it was local).
  It sees the shared state the tab shows now. -/
  update : ι → L → σ → L × List μ
  view : L → σ → Status → Html (Msg ι)

/-- The state of a shared app's `Program`. -/
structure Model (σ L : Type) where
  loc : L
  client : Client σ String
  /-- The server has given this tab an id (`client.id`), a secret and an epoch. -/
  joined : Bool := false
  /-- From `join`: the secret that goes with the id, and the epoch of the log this tab replays. -/
  secret : Nat := 0
  epoch : Nat := 0
  online : Bool := true
  /-- A `join` or `sync` request is in flight, and the timer ticks since it was issued. -/
  busy : Bool := false
  asked : Nat := 0
  /-- The waiting request (long poll) is in flight, and the timer ticks since it was issued. -/
  polling : Bool := false
  waited : Nat := 0
  long : Bool := true
  lost : Bool := false
  /-- Timer ticks since the last input from the user. -/
  idle : Nat := 0
  syncs : Nat := 0
  replays : Nat := 0
  errors : Nat := 0

variable {σ μ L ι : Type}

/-- What every tab runs: the machine over the strings in the log. -/
def Shared.wire (app : Shared σ μ L ι) : Machine σ String := app.machine.wire app.codec

/-- The shared state the tab shows: its confirmed state with its pending messages on top. This is
what `Shared.program` hands to the app's `view` and `update`. -/
def Shared.shown (app : Shared σ μ L ι) (m : Model σ L) : σ := m.client.view app.wire

/-- The time between two ticks of the tab's timer, in milliseconds. -/
def Model.period (m : Model σ L) : Nat := if m.long then retryMs else pollMs

/-- The tab has had no input for `idleMs`: it has stopped asking. -/
def Model.paused (m : Model σ L) : Bool := idleMs ≤ m.idle * m.period

def Model.status (m : Model σ L) : Status :=
  { id := if m.joined then some m.client.id else none, online := m.online, lost := m.lost, paused := m.paused,
    seen := m.client.seen, pending := m.client.pending.length, full := maxPending ≤ m.client.pending.length,
    syncs := m.syncs, replays := m.replays, errors := m.errors }

/-- The body of a sync request: "my pending messages; the log from where I am". -/
def syncBody (m : Model σ L) : String := Proto.encodeRequest (Proto.request m.epoch m.secret m.client)

/-- Start a round trip if none is running: `join` first; after that `sync`, in long-poll mode
only when there is something to send (the waiting request does the listening). -/
def request (m : Model σ L) : Model σ L × Cmd (Msg ι) :=
  if !m.online || m.busy || m.lost || m.paused then (m, .none)
  else if !m.joined then ({ m with busy := true, asked := 0 }, .fetch { method := "POST", url := "join" } .joined)
  else if m.long && m.client.pending.isEmpty then (m, .none)
  else ({ m with busy := true, asked := 0 }, .fetch { method := "POST", url := "sync", body := syncBody m } .synced)

/-- Long-poll mode: keep one waiting request open. -/
def poll (m : Model σ L) : Model σ L × Cmd (Msg ι) :=
  if !m.long || !m.online || m.lost || m.paused || !m.joined || m.polling then (m, .none)
  else ({ m with polling := true, waited := 0 },
        .fetch { method := "POST", url := "wait", body := syncBody m } .polled)

/-- Start whatever should be in flight and is not. -/
def kick (m : Model σ L) : Model σ L × Cmd (Msg ι) :=
  let (m, c1) := request (ι := ι) m
  let (m, c2) := poll (ι := ι) m
  (m, .batch #[c1, c2])

/-- A request that has had no answer for `giveUpMs` no longer counts as in flight, and is counted
as a failed request. The next `kick` asks again. -/
def giveUp (m : Model σ L) : Model σ L :=
  let late (ticks : Nat) : Bool := giveUpMs ≤ ticks * m.period
  let sync := m.busy && late m.asked
  let wait := m.polling && late m.waited
  { m with busy := m.busy && !sync, polling := m.polling && !wait, errors := m.errors + sync.toNat + wait.toNat }

/-- A response to a sync request arrived (to a round trip or to the waiting request). If it is a
reply for this tab's epoch, its entries are applied. Returns the model, and whether the reply
brought log entries. -/
def onReply (wire : Machine σ String) (r : Response) (m : Model σ L) : Model σ L × Bool :=
  -- with the switch off the tab is offline: a reply that still arrives is dropped
  if !m.online then (m, false)
  -- this tab's epoch is over
  else if r.status == Proto.goneStatus then ({ m with lost := true }, false)
  else match (if r.ok then Proto.decodeReply r.body else none) with
    -- a failed request, or a body that is not a reply: the next tick asks again
    | none => ({ m with errors := m.errors + 1 }, false)
    | some rep =>
      if rep.epoch != m.epoch then ({ m with lost := true }, false)
      else
        let c := m.client.receive wire rep.start rep.entries
        let foreign := (c.seen - m.client.seen) - (c.acked - m.client.acked)
        let replayed := foreign > 0 && !m.client.pending.isEmpty
        ({ m with client := c, syncs := m.syncs + 1, replays := m.replays + (if replayed then 1 else 0) },
         !rep.entries.isEmpty)

/-- One message of the program. -/
def Shared.step (app : Shared σ μ L ι) : Msg ι → Model σ L → Model σ L × Cmd (Msg ι)
  | .ui x, m =>
    let (loc, shared) := app.update x m.loc (app.shown m)
    -- input from the user: the tab is not idle, and resumes if it was paused
    let resumes := m.paused
    let m := { m with loc, idle := 0 }
    -- without an id, or once the log is lost, nothing shared can be done (views disable their
    -- controls then): the tab would show a change that can never reach a log. Nor is a message
    -- queued that is too long for any request, or that the queue has no room for.
    let texts := if !m.joined || m.lost then []
      else ((shared.map app.codec.enc).filter (·.utf8ByteSize ≤ Proto.maxMsgBytes)).take
        (maxPending - m.client.pending.length)
    let m := { m with client := texts.foldl Client.act m.client }
    -- a tab that resumes starts whatever should be in flight; otherwise a UI message starts a
    -- request only to send what it queued, and one that stays in the tab starts none
    if resumes then kick m else if texts.isEmpty then (m, .none) else request m
  | .online b, m => kick { m with online := b, idle := 0 }
  | .tick, m => kick (giveUp { m with idle := m.idle + 1, asked := m.asked + 1, waited := m.waited + 1 })
  | .joined r, m =>
    -- a tab joins once: its id never changes
    if m.joined then (m, .none)
    else match (if r.ok then Proto.decodeJoin r.body else none) with
      | some j =>
        kick { m with busy := false, joined := true, secret := j.secret, epoch := j.epoch,
                      client := Client.new app.wire j.id }
      | none => ({ m with busy := false, errors := m.errors + 1 }, .none)
  | .synced r, m =>
    let (m, more) := onReply app.wire r { m with busy := false }
    -- more to send (the rest of a long pending queue, or what was done while the request was in
    -- flight): now, not at the next tick. Never right after a reply with nothing in it.
    if more && !m.client.pending.isEmpty then request m else (m, .none)
  | .polled r, m =>
    let (m, more) := onReply app.wire r { m with polling := false }
    -- keep waiting. A request that came back with nothing is issued again at once only if the
    -- timer has ticked since it was issued: then the server did hold it. One that was answered
    -- at once (a server with no room to hold it, an error) waits for the next tick.
    if more || m.waited > 0 then poll m else (m, .none)

/-- The `Program` of a shared app. Flags: `"poll"` selects plain polling; anything else, long
poll. The flags also go to `initLocal`. The timer stops while the tab is paused or lost. -/
def Shared.program (app : Shared σ μ L ι) : Program (Model σ L) (Msg ι) where
  init flags := request { loc := app.initLocal flags, client := Client.new app.wire 0, long := flags != "poll" }
  update := app.step
  view m := app.view m.loc (app.shown m) m.status
  subscriptions m := if m.paused || m.lost then .none else .every m.period .tick

end LeanUI.Sync
