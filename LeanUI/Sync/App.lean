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
it. These are commands and a subscription every `Program` can use: the JavaScript runtime and the
patch protocol know nothing about shared state.

**Round trips.** A tab first asks `join` for its id and the epoch of the log. After that, one
request does both directions: "my pending messages; the log from where I am"
(`LeanUI.Sync.Proto`). There are two transports, chosen by the page's flags:

* long poll, the default: the tab keeps one request open (`sync?wait=…`), which the server
  answers when the log grows or when the wait is over, and it sends its own messages with a
  second request as soon as there are any. Replies may then overlap and arrive in any order,
  which `Client.receive` takes;
* plain polling, with the flags `"poll"`: one request every `pollMs`.

A request is issued right after a reply only if that reply carried log entries; otherwise the tab
waits for the next tick. So a server that answers at once with nothing, or with an error, is
asked again at the pace of the timer, not in a loop.

**Proved** (`LeanUI.Proofs.SyncApp`): after every list of this program's messages, which are UI
events, ticks and responses of any status and any body, the shared state the program shows is the
machine run from `init` over some list of (sender, string) entries. So a rule the app has proved
for every such list holds on what the program shows, whatever the server and the network do.

**Not proved**: that the round trips do their job (that a pending message reaches the log, that a
tab catches up). `tests/Sync.lean` runs this program against a sequencer, through a network with
faults, and checks that on simulated runs.
-/
@[expose] public section
namespace LeanUI.Sync

/-- Plain polling: the time between two requests, in milliseconds. -/
def pollMs : Nat := 300
/-- Long poll: how long the server may hold the waiting request, in milliseconds. -/
def waitMs : Nat := 20000
/-- Long poll: the timer that re-issues a request after a failure or a reply with nothing new,
in milliseconds. -/
def retryMs : Nat := 2000

/-- What a view may show about the connection. -/
structure Status where
  /-- This tab's id, once the server has given it one. -/
  id : Option Nat
  /-- The offline switch (`Msg.online`). -/
  online : Bool
  /-- The server answered for another epoch: the log this tab replayed is gone. The tab has
  stopped asking; a reload joins the new log, as a new tab. -/
  lost : Bool
  /-- Long poll (the default), or plain polling. -/
  long : Bool
  /-- Log entries received. -/
  seen : Nat
  /-- Own messages that are not confirmed yet. -/
  pending : Nat
  /-- Replies applied. -/
  syncs : Nat
  /-- Replies that put other tabs' entries under pending messages of this tab, which were then
  replayed on top of them. -/
  replays : Nat
  /-- Requests that failed, or whose reply could not be read. -/
  errors : Nat

/-- The messages of a shared app's `Program`. -/
inductive Msg (ι : Type) where
  /-- A message of the app's own UI. -/
  | ui (m : ι)
  /-- The offline switch: while it is off the tab sends nothing and drops what arrives. -/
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
  /-- The server has given this tab an id (`client.id`) and an epoch. -/
  joined : Bool := false
  online : Bool := true
  /-- A `join` or `sync` request is in flight. -/
  busy : Bool := false
  /-- The waiting request (long poll) is in flight. -/
  polling : Bool := false
  long : Bool := true
  /-- The epoch of the log this tab replays, from `join`. -/
  epoch : Nat := 0
  lost : Bool := false
  syncs : Nat := 0
  replays : Nat := 0
  errors : Nat := 0

variable {σ μ L ι : Type}

/-- What every tab runs: the machine over the strings in the log. -/
def Shared.wire (app : Shared σ μ L ι) : Machine σ String := app.machine.wire app.codec

/-- The shared state the tab shows: its confirmed state with its pending messages on top. This is
what `Shared.program` hands to the app's `view` and `update`. -/
def Shared.shown (app : Shared σ μ L ι) (m : Model σ L) : σ := m.client.view app.wire

def Model.status (m : Model σ L) : Status :=
  { id := if m.joined then some m.client.id else none, online := m.online, lost := m.lost, long := m.long,
    seen := m.client.seen, pending := m.client.pending.length, syncs := m.syncs, replays := m.replays,
    errors := m.errors }

/-- The body of a sync request: "my pending messages; the log from where I am". -/
def syncBody (m : Model σ L) : String := Proto.encodeRequest m.epoch m.client

/-- Start a round trip if none is running: `join` first; after that `sync`, in long-poll mode
only when there is something to send (the waiting request does the listening). -/
def request (m : Model σ L) : Model σ L × Cmd (Msg ι) :=
  if !m.online || m.busy || m.lost then (m, .none)
  else if !m.joined then ({ m with busy := true }, .fetch { method := "POST", url := "join" } .joined)
  else if m.long && m.client.pending.isEmpty then (m, .none)
  else ({ m with busy := true }, .fetch { method := "POST", url := "sync", body := syncBody m } .synced)

/-- Long-poll mode: keep one waiting request open. -/
def poll (m : Model σ L) : Model σ L × Cmd (Msg ι) :=
  if !m.long || !m.online || m.lost || !m.joined || m.polling then (m, .none)
  else ({ m with polling := true },
        .fetch { method := "POST", url := s!"sync?wait={waitMs}", body := syncBody m } .polled)

/-- Start whatever should be in flight and is not. -/
def kick (m : Model σ L) : Model σ L × Cmd (Msg ι) :=
  let (m, c1) := request (ι := ι) m
  let (m, c2) := poll (ι := ι) m
  (m, .batch #[c1, c2])

/-- A response to a sync request arrived (to a round trip or to the waiting request). If it is a
reply for this tab's epoch, its entries are applied, and if it carried any, `again` says what to
send next. -/
def onReply (wire : Machine σ String) (r : Response) (m : Model σ L)
    (again : Model σ L → Model σ L × Cmd (Msg ι)) : Model σ L × Cmd (Msg ι) :=
  -- with the switch off the tab is offline: a reply that still arrives is dropped
  if !m.online then (m, .none)
  -- 409: the server does not know this tab's epoch (its log is another one)
  else if r.status == 409 then ({ m with lost := true }, .none)
  else match (if r.ok then Proto.decodeReply r.body else none) with
    -- a failed request, or a body that is not a reply: the next tick asks again
    | none => ({ m with errors := m.errors + 1 }, .none)
    | some rep =>
      if rep.epoch != m.epoch then ({ m with lost := true }, .none)
      else
        let c := m.client.receive wire rep.start rep.ops
        let foreign := (c.seen - m.client.seen) - (c.acked - m.client.acked)
        let replayed := foreign > 0 && !c.pending.isEmpty
        let m := { m with client := c, syncs := m.syncs + 1, replays := m.replays + (if replayed then 1 else 0) }
        -- a reply with no entries is never followed by a request at once: the next tick asks
        if rep.ops.isEmpty then (m, .none) else again m

/-- One message of the program. -/
def Shared.step (app : Shared σ μ L ι) : Msg ι → Model σ L → Model σ L × Cmd (Msg ι)
  | .ui x, m =>
    let (loc, shared) := app.update x m.loc (app.shown m)
    let m := { m with loc }
    -- without an id, or once the log is lost, nothing shared can be done (views disable their
    -- controls then): the tab would show a change that can never reach a log
    if shared.isEmpty || !m.joined || m.lost then (m, .none)
    else request { m with client := shared.foldl (fun c x => c.act (app.codec.enc x)) m.client }
  | .tick, m => kick m
  | .online b, m => kick { m with online := b }
  | .joined r, m =>
    -- a tab joins once: its id never changes
    if m.joined then (m, .none)
    else match (if r.ok then Proto.decodeJoin r.body else none) with
      | some j => kick { m with busy := false, joined := true, epoch := j.epoch, client := Client.new app.wire j.id }
      | none => ({ m with busy := false, errors := m.errors + 1 }, .none)
  | .synced r, m =>
    -- more to send (the rest of a long pending queue, or what was done while the request was in
    -- flight): now, not at the next tick
    onReply app.wire r { m with busy := false } fun m =>
      if m.client.pending.isEmpty then (m, .none) else request m
  -- keep waiting for more
  | .polled r, m => onReply app.wire r { m with polling := false } poll

/-- The `Program` of a shared app. Flags: `"poll"` selects plain polling; anything else, long
poll. The flags also go to `initLocal`. -/
def Shared.program (app : Shared σ μ L ι) : Program (Model σ L) (Msg ι) where
  init flags := request { loc := app.initLocal flags, client := Client.new app.wire 0, long := flags != "poll" }
  update := app.step
  view m := app.view m.loc (app.shown m) m.status
  subscriptions m := .every (if m.long then retryMs else pollMs) .tick

end LeanUI.Sync
