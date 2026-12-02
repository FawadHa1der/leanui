module
public import LeanUI.App
public import LeanUI.Sync
public import LeanUI.Sync.Proto
/-!
# A shared app as a `Program`

`Shared` is what an app with shared state writes: the shared machine and its codec, the state
that stays in the tab, how a UI message changes that state and which shared messages it sends,
and the view of (local state, shared state, connection status). `Shared.program` turns it into an
ordinary `Program`. The program owns the `Sync.Client`, the round trips (`Cmd.fetch` to `join`
and `sync`, relative to the page) and the timer (`Sub.every`), so the app has no networking in
it. These are commands and a subscription every `Program` can use: the JavaScript runtime and
the patch protocol know nothing about shared state.

**Round trips** (`LeanUI.Sync.Proto`). A tab first asks `join` for its id, the secret that goes
with it, and the epoch of the log. Every later request (`sync`) carries all three, and does both
directions: "my pending messages; the log from where I am". The tab polls, with one request in
flight at a time: it sends one `sync` request at every tick of its timer (`pollMs`, one second)
and one at once for a shared message of its user; after a reply it asks again at once only
while it is behind or has more to send (next paragraph). So a change that is in the log shows
in the other tabs up to a second later, and a server gets one request a second from every tab
that is asking, whether anything changed or not, and one for each shared message a user sends.

**No request in a loop.** After the `join` reply the tab sends its first `sync` request at once.
After that, a request follows a reply at once if and only if the reply brought the tab log
entries it did not have (its `seen` grew) and there is more to do: the reply says that the log
goes on beyond it (`more`: the room cut the reply at its limit), or the tab still has messages
to send (the rest of a long queue, or what its user did while the request was in flight). So a
tab that is behind reads the log in back-to-back round trips and asks nothing after the reply
that says the log ends, and a tab with a long queue sends it in back-to-back round trips. A tab
that only listens asks once per tick however fast the log grows, unless more than one full
reply of entries arrived since its last request. A shared message of the tab's own user costs
at most one request of its own: the reply that confirms it is followed by another only if the
log goes on beyond it or more messages wait. A reply that brings the tab nothing new is never
followed at once, whatever it says: an empty one, a stale one or one that arrives twice, an
error, entries the tab already has. The next request then waits for a tick of the timer or for
the user: a shared message is sent at once, and so is a request when the user turns the offline
switch on or resumes a paused tab; while a request is in flight, they wait for the next one. A
UI message that stays in the tab starts no request. So after its first `sync` request, every
request of a tab that is not paced by the timer or caused by its user is paid for by at least
one new log entry: a server that answers at once with nothing new, or with an error, is asked
again at the pace of the timer, and once more for each of those inputs. (A tab that is paused,
or whose log is lost, issues no request at all: see below.)

**A request with no answer is given up.** The tab counts the timer ticks since it issued its
request. One that has had neither a response nor an error for `giveUpMs` no longer counts as in
flight: the tab counts a failed request and asks again. Without this, one connection that hangs
would stall the tab for good, since it waits for one request at a time. If the answer still
arrives, it is taken like any other reply, and `Client.receive` uses only what is new in it. The
request itself is not aborted (there is no command for that): the browser keeps its connection
until the browser ends it. So "one request in flight" is one request the tab waits for; requests
it gave up may still be open, and the late answer to one of them ends the wait for the current
one as well.

**Idle tabs stop asking.** After `idleMs` without input from its user (counted in timer ticks) a
tab is paused: it issues no request and stops its timer. The next input (any UI message, or the
offline switch) resumes it.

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
tab catches up), and anything about when a request is issued: the rule above, giving a request
up, the idle stop and the resume are tested, not proved. `tests/Sync.lean` runs this program
against the room, through a network with faults, and checks all of it on simulated runs.
-/
@[expose] public section
namespace LeanUI.Sync

/-- The time between two ticks of a tab's timer, at each of which the tab asks, in milliseconds:
one second, because the native server spends CPU on every request, an empty one included: three
to four milliseconds on a `sync` request where it was measured (`docs/SYNC.md`, section 4). -/
def pollMs : Nat := 1000
/-- How long a tab keeps asking without input from its user, in milliseconds. -/
def idleMs : Nat := 180000
/-- How long a tab waits for the answer to a request before it gives the request up, in
milliseconds: ten ticks, so that a connection that hangs stalls the tab for ten seconds and not
for good. An answer that takes longer is asked for again, and is still applied when it arrives. -/
def giveUpMs : Nat := 10000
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
  /-- A request (`join` or `sync`) is in flight, and the timer ticks since it was issued. -/
  busy : Bool := false
  asked : Nat := 0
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

/-- The tab has had no input for `idleMs`: it has stopped asking. -/
def Model.paused (m : Model σ L) : Bool := idleMs ≤ m.idle * pollMs

def Model.status (m : Model σ L) : Status :=
  { id := if m.joined then some m.client.id else none, online := m.online, lost := m.lost, paused := m.paused,
    seen := m.client.seen, pending := m.client.pending.length, full := maxPending ≤ m.client.pending.length,
    syncs := m.syncs, replays := m.replays, errors := m.errors }

/-- The body of a sync request: "my pending messages; the log from where I am". -/
def syncBody (m : Model σ L) : String := Proto.encodeRequest (Proto.request m.epoch m.secret m.client)

/-- Start a round trip if none is running: `join` first, after that `sync`. -/
def request (m : Model σ L) : Model σ L × Cmd (Msg ι) :=
  if !m.online || m.busy || m.lost || m.paused then (m, .none)
  else if !m.joined then ({ m with busy := true, asked := 0 }, .fetch { method := "POST", url := "join" } .joined)
  else ({ m with busy := true, asked := 0 }, .fetch { method := "POST", url := "sync", body := syncBody m } .synced)

/-- A request that has had no answer for `giveUpMs` no longer counts as in flight, and is counted
as a failed request. The next `request` asks again. -/
def giveUp (m : Model σ L) : Model σ L :=
  if m.busy && giveUpMs ≤ m.asked * pollMs then { m with busy := false, errors := m.errors + 1 } else m

/-- A response to a sync request arrived. If it is a reply for this tab's epoch, its entries are
applied. Returns the model, and whether the tab asks again at once: the reply brought it log
entries it did not have (its `seen` grew), and there is more to do: the reply says that the log
goes on (`more`), or the tab still has messages to send. -/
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
         m.client.seen < c.seen && (rep.more || !c.pending.isEmpty))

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
    -- a tab that resumes asks at once; otherwise a UI message starts a request only to send what
    -- it queued, and one that stays in the tab starts none
    if resumes || !texts.isEmpty then request m else (m, .none)
  | .online b, m => request { m with online := b, idle := 0 }
  | .tick, m => request (giveUp { m with idle := m.idle + 1, asked := m.asked + 1 })
  | .joined r, m =>
    -- a tab joins once: its id never changes
    if m.joined then (m, .none)
    else match (if r.ok then Proto.decodeJoin r.body else none) with
      | some j =>
        request { m with busy := false, joined := true, secret := j.secret, epoch := j.epoch,
                         client := Client.new app.wire j.id }
      | none => ({ m with busy := false, errors := m.errors + 1 }, .none)
  | .synced r, m =>
    let (m, again) := onReply app.wire r { m with busy := false }
    -- the reply brought new entries and there is more to do (the rest of a long log, or messages
    -- still to send): ask now, not at the next tick. Never right after a reply that brought
    -- nothing new, whatever it says.
    if again then request m else (m, .none)

/-- The `Program` of a shared app. The page's flags go to `initLocal`. The timer stops while the
tab is paused or lost. -/
def Shared.program (app : Shared σ μ L ι) : Program (Model σ L) (Msg ι) where
  init flags := request { loc := app.initLocal flags, client := Client.new app.wire 0 }
  update := app.step
  view m := app.view m.loc (app.shown m) m.status
  subscriptions m := if m.paused || m.lost then .none else .every pollMs .tick

end LeanUI.Sync
