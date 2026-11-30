module
public import LeanUI.App
public import LeanUI.Sync
/-!
# A shared app as a LeanUI `Program` (spike)

`Shared` is what an app with shared state writes: the shared machine and its codec, its local
state (a draft, a name: what stays in the tab), how a UI message changes the local state and which
shared messages it logs, and the view of (local state, shared state, connection status).
`Shared.program` turns it into an ordinary `Program`: it owns the `Sync.Client`, the round trips
(`Cmd.fetch` to `join` and `sync`, relative to the page) and the retry timer (`Sub.every`).
No change to the JavaScript runtime or to the patch protocol: it uses commands that exist.

Two transports, chosen by the page's flags: by default the tab asks every 300 ms; with `long` it
keeps one request open that the server answers when the log grows (`sync?wait=20000`), and sends
its own messages with a second request. Replies may then overlap and arrive in any order, which
`Client.receive` is proved to take.

The shared `step` has no commands, so replaying a message never repeats an effect. Not proved:
this file (the glue between the proved functions and `fetch`).
-/
@[expose] public section
namespace LeanUI.Sync

/-- What a view may show about the connection. -/
structure Status where
  /-- This tab's id, once the server has given it one. -/
  id : Option Nat
  online : Bool
  /-- The server lost its log (it answered for another epoch): reload. -/
  lost : Bool
  long : Bool
  /-- Log entries received, messages not confirmed yet, replies applied, replies that put other
  people's entries under pending messages, failed requests. -/
  seen : Nat
  pending : Nat
  syncs : Nat
  replays : Nat
  errors : Nat

inductive Msg (ι : Type) where
  /-- A message of the app's own UI. -/
  | ui (m : ι)
  /-- The offline switch. -/
  | online (b : Bool)
  | tick
  | joined (r : Response)
  | synced (r : Response)
  | polled (r : Response)

structure Shared (σ μ L ι : Type) where
  machine : Machine σ μ
  codec : Codec μ
  initLocal : String → L
  /-- A UI message: the new local state and the shared messages to log (none: it was local).
  It sees what the tab shows now. -/
  update : ι → L → σ → L × List μ
  view : L → σ → Status → Html (Msg ι)

structure Model (σ L : Type) where
  loc : L
  client : Client σ String
  joined : Bool := false
  online : Bool := true
  /-- A round trip is in flight. -/
  busy : Bool := false
  /-- The waiting request (long poll) is in flight. -/
  polling : Bool := false
  long : Bool := false
  epoch : Option Nat := none
  lost : Bool := false
  syncs : Nat := 0
  replays : Nat := 0
  errors : Nat := 0

variable {σ μ L ι : Type}

/-- What every tab runs: the machine over the strings in the log. -/
def Shared.wire (app : Shared σ μ L ι) : Machine σ String := app.machine.wire app.codec

def Model.status (m : Model σ L) : Status :=
  { id := if m.joined then some m.client.id else none, online := m.online, lost := m.lost, long := m.long,
    seen := m.client.seen, pending := m.client.pending.length, syncs := m.syncs, replays := m.replays,
    errors := m.errors }

def syncBody (m : Model σ L) : String := Proto.encodeRequest (m.epoch.getD 0) m.client

/-- Start a round trip if none is running: join first, then "my pending ops; the log from `seen`".
In long-poll mode only when there is something to send. -/
def request (m : Model σ L) : Model σ L × Cmd (Msg ι) :=
  if !m.online || m.busy || m.lost then (m, .none)
  else if !m.joined then ({ m with busy := true }, .fetch { method := "POST", url := "join" } .joined)
  else if m.long && m.client.pending.isEmpty then (m, .none)
  else ({ m with busy := true }, .fetch { method := "POST", url := "sync", body := syncBody m } .synced)

/-- Long-poll mode: keep one waiting request open. -/
def poll (m : Model σ L) : Model σ L × Cmd (Msg ι) :=
  if !m.long || !m.online || m.lost || !m.joined || m.polling then (m, .none)
  else ({ m with polling := true }, .fetch { method := "POST", url := "sync?wait=20000", body := syncBody m } .polled)

def kick (m : Model σ L) : Model σ L × Cmd (Msg ι) :=
  let (m, c1) := request (ι := ι) m
  let (m, c2) := poll (ι := ι) m
  (m, .batch #[c1, c2])

/-- A reply arrived (to a round trip or to the waiting request). `none`: it could not be used. -/
def applyReply (wire : Machine σ String) (r : Response) (m : Model σ L) : Option (Model σ L) :=
  -- with the switch off the tab is offline: a reply that still arrives is dropped
  if !m.online then some m
  -- 409: the server does not know this tab's epoch (it restarted and its log is gone)
  else if r.status == 409 then some { m with lost := true }
  else match (if r.ok then Proto.decodeReply r.body else none) with
    | none => none
    | some rep =>
      if m.epoch.any (· != rep.epoch) then some { m with lost := true }
      else
        let c := m.client.receive wire rep.start rep.ops
        let foreign := (c.seen - m.client.seen) - (c.acked - m.client.acked)
        let replayed := foreign > 0 && !m.client.pending.isEmpty
        some { m with client := c, epoch := some rep.epoch, syncs := m.syncs + 1,
                      replays := m.replays + (if replayed then 1 else 0) }

def Shared.step (app : Shared σ μ L ι) : Msg ι → Model σ L → Model σ L × Cmd (Msg ι)
  | .ui x, m =>
    let (loc, shared) := app.update x m.loc (m.client.view app.wire)
    let m := { m with loc }
    -- before the tab has an id nothing shared can be done (views disable their controls until then)
    if shared.isEmpty || !m.joined then (m, .none)
    else request { m with client := shared.foldl (fun c x => (c.act (app.codec.enc x)).1) m.client }
  | .tick, m => kick m
  | .online b, m => kick { m with online := b }
  | .joined r, m =>
    -- the reply is "<id> <epoch>"
    match (if r.ok then (r.body.splitOn " ").map (·.toNat?) else []) with
    | [some cid, some epoch] =>
      kick { m with busy := false, joined := true, epoch := some epoch, client := Client.new app.wire cid }
    | _ => ({ m with busy := false, errors := m.errors + 1 }, .none)
  | .synced r, m =>
    match applyReply app.wire r { m with busy := false } with
    | none => ({ m with busy := false, errors := m.errors + 1 }, .none)
    -- something was done while the request was in flight: send it now rather than at the next tick
    | some m => if m.client.pending.isEmpty || !m.online then (m, .none) else request m
  | .polled r, m =>
    match applyReply app.wire r { m with polling := false } with
    -- a failed waiting request is retried at the next tick, not at once
    | none => ({ m with polling := false, errors := m.errors + 1 }, .none)
    | some m => poll m

/-- The `Program` of a shared app. Flags: `long` selects long-poll mode. -/
def Shared.program (app : Shared σ μ L ι) : Program (Model σ L) (Msg ι) where
  init flags := request { loc := app.initLocal flags, client := Client.new app.wire 0, long := flags == "long" }
  update := app.step
  view m := app.view m.loc (m.client.view app.wire) m.status
  subscriptions m := .every (if m.long then 2000 else 300) .tick

end LeanUI.Sync
