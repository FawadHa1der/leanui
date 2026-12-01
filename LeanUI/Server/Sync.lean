module
public import LeanUI.Server.Http
public import LeanUI.Sync.Room
/-!
# Shared state by replay: the route of a room

`SyncRoom` is a room (`LeanUI.Sync.Room`) as a server keeps it: its limits, and its state in one
reference in this process's memory. `SyncRoom.route` answers the two requests of a shared app's
tabs (`LeanUI.Sync.App`), below wherever it is mounted:

* `POST join`: a new id, with a secret of 128 bits from the operating system's random source;
* `POST sync`: "my pending messages; the log from where I am".

```lean
let room ← SyncRoom.new
serve {} (Route.under "/together" (Route.first [room.route, Static.route { root := "dist/together" }]))
```

Everything the server decides is in the pure function `Room.step` of `LeanUI.Sync.Room`, about
which `LeanUI.Proofs.SyncRoom` has theorems. This module is the shell around it, and it is
tested, not proved (`tests/Server.lean`): it reads the body as UTF-8, applies `Room.step` to the
state in one atomic step (`IO.Ref.modifyGet`: that is the single writer), and writes the answer
with the status and the body the room gives it (`Answer.status`, `Answer.body`). Every request
is answered at once, with what the room holds when it arrives.

The statuses: 200 with a body for `join` and for a slice of the log; 409 when the request's epoch
is over (the tab has to reload); 403 for an unknown id or a wrong secret; 400 for a body that is
not a request; 413 for one that is too large. Every answer of the room says
`Cache-Control: no-store`.

Nothing is kept: when the process ends, the log is gone, and the next process has another epoch.
Without the secret of an id no request writes under that id; there is no other protection. Anyone
can join, and anyone can make the room start over, by joining `Limits.maxIds` times or, with far
fewer requests, by filling the log (`Limits.maxLog` entries, `Limits.maxMsgs` per request).
-/
public section
namespace LeanUI.Server
open Std.Async

/-- A room as a server keeps it. -/
structure SyncRoom where
  lim : Sync.Limits
  ref : IO.Ref Sync.Room

namespace SyncRoom

/-- Random bytes as a number. -/
def natOfBytes (bs : ByteArray) : Nat := bs.foldl (fun n b => n * 256 + b.toNat) 0

/-- A new room. Its first epoch is 64 bits from the operating system's random source, so tabs of
an earlier process are refused. -/
def new (lim : Sync.Limits := {}) : IO SyncRoom := do
  let epoch := natOfBytes (← IO.getRandomBytes 8)
  return { lim, ref := ← IO.mkRef { epoch } }

/-- The room's state now, for tests and for counts (log length, ids). It holds every tab's
secret: never print it or serve it. -/
def state (room : SyncRoom) : BaseIO Sync.Room := room.ref.get

/-- An answer as a response. -/
def toRes (a : Sync.Answer) : Res := (Res.text a.body a.status).withHeader "cache-control" "no-store"

/-- One request, in one atomic step: `Room.step` on the room's state. -/
def step (room : SyncRoom) (req : Sync.Room.Req) : BaseIO Res :=
  toRes <$> room.ref.modifyGet fun st => (st.step room.lim req).swap

/-- The two requests of a room, below the mount point. -/
def route (room : SyncRoom) : Route := Route.first [
  Route.post "/join" fun _ => do
    room.step (.join (natOfBytes (← IO.getRandomBytes 16))),
  Route.post "/sync" fun req =>
    match req.bodyText? with
    | some body => room.step (.sync body)
    | none => pure (toRes .malformed)]

end SyncRoom
end LeanUI.Server
