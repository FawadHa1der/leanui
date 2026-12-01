module
public import LeanUI.Server.Http
public import LeanUI.Sync.Room
/-!
# Shared state by replay: the route of a room

`SyncRoom` is a room (`LeanUI.Sync.Room`) as a server keeps it: its limits, and its state in one
reference in this process's memory. `SyncRoom.route` answers the three requests of a shared app's
tabs (`LeanUI.Sync.App`), below wherever it is mounted:

* `POST join`: a new id, with a secret of 128 bits from the operating system's random source;
* `POST sync`: "my pending messages; the log from where I am", answered at once;
* `POST wait`: the same request, held while there is nothing to return (long poll).

```lean
let room ← SyncRoom.new
serve {} (Route.under "/together" (Route.first [room.route, Static.route { root := "dist/together" }]))
```

Everything the server decides is in the pure functions of `LeanUI.Sync.Room`, about which
`LeanUI.Proofs.SyncRoom` has theorems. This module is the shell around them, and it is tested,
not proved (`tests/Server.lean`): it reads the body as UTF-8, applies one of those functions to
the state in one atomic step (`IO.Ref.modifyGet`: that is the single writer), and writes the
answer in the text format of `LeanUI.Sync.Proto`.

**Held requests.** A request the room wants held waits on a promise of its own, which is put on
the list of held requests in the same atomic step that decided to hold it. The step of any
request that changes the room (the log grew, or the room started over) takes the whole list and
resolves it, so no change is missed; and a timer resolves the promise after `Limits.waitMs`. Then
`Room.resume` answers the request and takes it off the list. A request whose client went away is
answered all the same, when its time is up.

The statuses: 200 with a body for `join` and for a slice of the log; 409 when the request's epoch
is over (the tab has to reload); 403 for an unknown id or a wrong secret; 400 for a body that is
not a request; 413 for one that is too large.

Nothing is kept: when the process ends, the log is gone, and the next process has another epoch.
Without the secret of an id no request writes under that id; there is no other protection. Anyone
can join, anyone who joined can keep `Limits.maxWaiting` requests held (the other tabs then fall
back to polling), and anyone can make the room start over by joining `Limits.maxIds` times.
-/
public section
namespace LeanUI.Server
open Std.Async

/-- What the route keeps of a room: its state, and the requests it holds. -/
structure SyncRoom.Live where
  room : Sync.Room
  /-- The held requests: a ticket and the promise the request waits on. -/
  held : Array (Nat × IO.Promise Unit) := #[]
  /-- Tickets given out so far. -/
  tickets : Nat := 0

/-- A room as a server keeps it. -/
structure SyncRoom where
  lim : Sync.Limits
  live : IO.Ref SyncRoom.Live

namespace SyncRoom

/-- Random bytes as a number. -/
def natOfBytes (bs : ByteArray) : Nat := bs.foldl (fun n b => n * 256 + b.toNat) 0

/-- A new room. Its first epoch is 64 bits from the operating system's random source, so tabs of
an earlier process are refused. -/
def new (lim : Sync.Limits := {}) : IO SyncRoom := do
  let epoch := natOfBytes (← IO.getRandomBytes 8)
  return { lim, live := ← IO.mkRef { room := { epoch } } }

/-- The room's state now (tests, monitoring). -/
def state (room : SyncRoom) : BaseIO Sync.Room := return (← room.live.get).room

/-- An answer as a response. -/
def toRes (a : Sync.Answer) : Res :=
  let res := match a with
    | .joined j => Res.text (Sync.Proto.encodeJoin j)
    | .entries r => Res.text (Sync.Proto.encodeReply r)
    | .gone => Res.text "this epoch is over" 409
    | .refused => Res.text "unknown id or wrong secret" 403
    | .malformed => Res.badRequest "not a sync request"
    | .tooLarge => Res.text "request too large" 413
    -- never sent: a held request is answered by `Room.resume`
    | .hold .. => Res.text "held" 500
  res.withHeader "cache-control" "no-store"

/-- One request in one atomic step: `f` on the room. If it changed the room (the log grew, or the
room started over), every held request is released. If the answer is `hold`, `p` goes on the list
of held requests; the ticket to take it off again is returned. -/
def step (room : SyncRoom) (f : Sync.Room → Sync.Room × Sync.Answer) (p : IO.Promise Unit) :
    BaseIO (Sync.Answer × Nat) := do
  let (a, ticket, release) ← room.live.modifyGet fun s =>
    let (r, a) := f s.room
    let changed := r.epoch != s.room.epoch || r.seq.log.size != s.room.seq.log.size
    let (held, release) := if changed then (#[], s.held) else (s.held, #[])
    match a with
    | .hold .. => ((a, s.tickets, release), { room := r, held := held.push (s.tickets, p), tickets := s.tickets + 1 })
    | _ => ((a, 0, release), { s with room := r, held })
  for (_, q) in release do q.resolve ()
  return (a, ticket)

/-- `POST sync` (`wait := false`) and `POST wait`. -/
def sync (room : SyncRoom) (req : Req) (wait : Bool) : Async Res := do
  let some body := req.bodyText? | return toRes .malformed
  let p ← IO.Promise.new
  match ← room.step (·.sync room.lim body wait) p with
  | (.hold epoch start, ticket) =>
    -- held until a request changes the room, or for `waitMs`
    background do
      sleep (.ofNat room.lim.waitMs)
      p.resolve ()
    await p
    let a ← room.live.modifyGet fun s =>
      let (r, a) := s.room.resume room.lim epoch start
      (a, { s with room := r, held := s.held.filter (·.1 != ticket) })
    return toRes a
  | (a, _) => return toRes a

/-- `POST join`. -/
def join (room : SyncRoom) : Async Res := do
  let secret := natOfBytes (← IO.getRandomBytes 16)
  let (a, _) ← room.step (·.join room.lim secret) (← IO.Promise.new)
  return toRes a

/-- The three requests of a room, below the mount point. -/
def route (room : SyncRoom) : Route := Route.first [
  Route.post "/join" fun _ => room.join,
  Route.post "/sync" fun req => room.sync req false,
  Route.post "/wait" fun req => room.sync req true]

end SyncRoom
end LeanUI.Server
