module
public import LeanUI.Sync
public import Together
/-!
# Simulation of shared state by replay (spike)

    leanui-sync-sim [rooms] [events per room] [seed]

Rooms of four clients on the Together sheet, the proved functions (`Server.submit`, `Client.act`,
`Client.receive`, `Client.outbox`) and a network that loses nothing but reorders, repeats and
delays everything: ops are delivered in any order, some several times; replies are slices taken
at any time from any start (overlapping, stale, leaving a gap) and arrive in any order, some twice.

Checked at run time, on the compiled code: every view any client ever shows keeps the sheet valid;
before the final flush, nothing a client did is lost or doubled; after it, every client shows the
replay of the log. The final line is a hash of every room's final sheet and log length, so a
native and a wasm64 build can be compared.
-/
public section
open LeanUI.Sync Together

namespace SyncSim

instance : Inhabited (Op String) := ⟨⟨0, 0, ""⟩⟩
instance : Inhabited (Client Seats.State String) := ⟨Client.new Seats.wire 0⟩

structure Rng where
  s : UInt64

def Rng.next (r : Rng) : UInt64 × Rng :=
  let x := r.s
  let x := x ^^^ (x <<< 13)
  let x := x ^^^ (x >>> 7)
  let x := x ^^^ (x <<< 17)
  (x, ⟨x⟩)

abbrev SimM := StateM Rng

def below (n : Nat) : SimM Nat := do
  let (x, r) := (← get).next
  set r
  return (x >>> 11).toNat % n

structure Stats where
  events : Nat := 0
  acts : Nat := 0
  submitted : Nat := 0
  accepted : Nat := 0
  replies : Nat := 0
  repliesNoProgress : Nat := 0
  viewChecks : Nat := 0
  badViews : Nat := 0
  lostChecks : Nat := 0
  lost : Nat := 0
  convChecks : Nat := 0
  diverged : Nat := 0
  logTotal : Nat := 0
  /-- Sum of the log's length at each poll (so the mean shows how much happened before the flush). -/
  midLog : Nat := 0
  polls : Nat := 0
  /-- Ops accepted before the final flush. -/
  acceptedMid : Nat := 0
  /-- Replies that put other clients' entries under pending messages. -/
  rebases : Nat := 0
  hash : UInt64 := 14695981039346656037

def fnv (h : UInt64) (s : String) : UInt64 := s.foldl (fun h c => (h ^^^ c.toNat.toUInt64) * 1099511628211) h

/-- The proved invariant, evaluated: nobody twice, no shift over its seats. -/
def okB (s : Seats.State) : Bool :=
  let names := s.seats.map (·.2)
  names.eraseDups.length == names.length &&
    (List.range Seats.shifts.length).all fun k => (Seats.taken k s).length ≤ Seats.cap k

structure Room where
  server : Server String := {}
  clients : Array (Client Seats.State String)
  /-- Ghost: what each client's user did. -/
  sent : Array (List String)
  net : Array (Op String) := #[]
  replies : Array (Nat × Nat × List (Op String)) := #[]
  /-- A mostly working network (odd rooms): most ops reach the server at once and most replies
  arrive at once, with copies still arriving late; so the log grows during the run and clients keep
  replaying pending messages over other people's entries. Even rooms get the hostile network only. -/
  healthy : Bool := false

def people : Array String := #["ann", "bob", "cy", "dee", "eve"]

def Room.new (n : Nat) (healthy : Bool) : Room :=
  { clients := (Array.range n).map fun i => Client.new Seats.wire (i + 1), sent := Array.replicate n [], healthy }

def step (room : Room) (st : Stats) : SimM (Room × Stats) := do
  let i ← below room.clients.size
  let c := room.clients[i]!
  let st := { st with events := st.events + 1 }
  let kind ← below 10
  if kind < 3 then
    -- the user acts: it shows at once; the op goes out, sometimes twice
    let k ← below 4
    let who := people[(← below people.size)]!
    let m : Seats.Msg := if (← below 3) == 0 then .leave k who else .take k who
    let (c, op) := c.act (Seats.enc m)
    let direct := room.healthy && (← below 100) < 85
    let before := room.server.log.length
    -- as a real round trip does: all that is pending, in order
    let server := if direct then c.outbox.foldl Server.submit room.server else room.server
    let net := if direct then room.net else room.net.push op
    let net := if (← below 4) == 0 then net.push op else net
    let ok := okB (c.view Seats.wire)
    return ({ room with server, clients := room.clients.set! i c, sent := room.sent.modify i (· ++ [Seats.enc m]), net },
            { st with acts := st.acts + 1, viewChecks := st.viewChecks + 1, badViews := st.badViews + (if ok then 0 else 1),
                      submitted := st.submitted + (if direct then c.pending.length else 0), accepted := st.accepted + (server.log.length - before),
                      acceptedMid := st.acceptedMid + (server.log.length - before) })
  else if kind == 3 then
    -- the client re-sends everything that is pending
    return ({ room with net := room.net ++ c.outbox.toArray }, st)
  else if kind < 7 then
    -- the network delivers some op in flight: any order, sometimes keeping a copy for later
    if room.net.isEmpty then return (room, st)
    -- two times in three the oldest one (so the log grows during the run), else any
    let j ← if (← below 3) < 2 then pure 0 else below room.net.size
    let op := room.net[j]!
    let before := room.server.log.length
    let server := room.server.submit op
    let net := if (← below 3) == 0 then room.net else room.net.eraseIdxIfInBounds j
    return ({ room with server, net },
            { st with submitted := st.submitted + 1, accepted := st.accepted + (server.log.length - before),
                      acceptedMid := st.acceptedMid + (server.log.length - before) })
  else if kind < 9 then
    -- the client asks for a slice: mostly from where it is, sometimes from earlier, sometimes past a gap
    let pick ← below 6
    let start ← if pick == 0 then below (c.seen + 1) else if pick == 1 then (do pure (c.seen + (← below 3))) else pure c.seen
    let len ← below 40
    let st := { st with midLog := st.midLog + room.server.log.length }
    let st := { st with polls := st.polls + 1 }
    let ops := room.server.slice start len
    if room.healthy && (← below 100) < 80 then
      -- the reply arrives at once (and sometimes a copy arrives again later)
      let c' := c.receive Seats.wire start ops
      let replies := if (← below 4) == 0 then room.replies.push (i, start, ops) else room.replies
      let ok := okB (c'.view Seats.wire)
      let rebased := c'.seen - c.seen > c'.acked - c.acked && !c.pending.isEmpty
      return ({ room with clients := room.clients.set! i c', replies },
              { st with replies := st.replies + 1, repliesNoProgress := st.repliesNoProgress + (if c'.seen == c.seen then 1 else 0),
                        viewChecks := st.viewChecks + 1, badViews := st.badViews + (if ok then 0 else 1),
                        rebases := st.rebases + (if rebased then 1 else 0) })
    return ({ room with replies := room.replies.push (i, start, ops) }, st)
  else
    -- some reply in flight arrives: any order, sometimes kept to arrive again
    if room.replies.isEmpty then return (room, st)
    let j ← below room.replies.size
    let (ci, start, ops) := room.replies[j]!
    let c := room.clients[ci]!
    let c' := c.receive Seats.wire start ops
    let replies := if (← below 4) == 0 then room.replies else (room.replies.set! j room.replies.back!).pop
    let ok := okB (c'.view Seats.wire)
    let rebased := c'.seen - c.seen > c'.acked - c.acked && !c.pending.isEmpty
    return ({ room with clients := room.clients.set! ci c', replies },
            { st with replies := st.replies + 1, repliesNoProgress := st.repliesNoProgress + (if c'.seen == c.seen then 1 else 0),
                      viewChecks := st.viewChecks + 1, badViews := st.badViews + (if ok then 0 else 1),
                      rebases := st.rebases + (if rebased then 1 else 0) })

/-- End of a room: check that nothing is lost mid-flight, then flush and check convergence. -/
def finish (room : Room) (st : Stats) : Stats := Id.run do
  let mut st := st
  let log := room.server.log
  for i in [0:room.clients.size] do
    let c := room.clients[i]!
    let mine := msgs (ownOps c.id (log.take c.seen)) ++ c.pending
    st := { st with lostChecks := st.lostChecks + 1, lost := st.lost + (if mine == room.sent[i]! then 0 else 1) }
  -- deliver what is outstanding, in order; then everyone reads the whole log
  let mut server := room.server
  for c in room.clients do
    server := c.outbox.foldl Server.submit server
  let truth := (Seats.wire.run Seats.wire.init (msgs server.log)).render
  for i in [0:room.clients.size] do
    let c := room.clients[i]!.receive Seats.wire 0 server.log
    let same := c.pending.isEmpty && c.seen == server.log.length &&
      (c.view Seats.wire).render == truth && msgs (ownOps c.id server.log) == room.sent[i]!
    st := { st with convChecks := st.convChecks + 1, diverged := st.diverged + (if same then 0 else 1) }
  return { st with logTotal := st.logTotal + server.log.length, hash := fnv (fnv st.hash truth) (toString server.log.length) }

def runRoom (events : Nat) (healthy : Bool) (st : Stats) : SimM Stats := do
  let mut room := Room.new 4 healthy
  let mut st := st
  for _ in [0:events] do
    let (r, s) ← step room st
    room := r; st := s
  return finish room st

def run (rooms events seed : Nat) : Stats := Id.run do
  let mut rng : Rng := ⟨seed.toUInt64 * 2654435761 + 88172645463325252⟩
  let mut st : Stats := {}
  for k in [0:rooms] do
    let (s, r) := (runRoom events (k % 2 == 1) st).run rng
    st := s; rng := r
  return st

end SyncSim

def main (args : List String) : IO UInt32 := do
  let arg (i : Nat) (d : Nat) := (args[i]?.bind (·.toNat?)).getD d
  let st := SyncSim.run (arg 0 100) (arg 1 1000) (arg 2 1)
  IO.println s!"events {st.events} acts {st.acts} submissions {st.submitted} accepted before the final flush {st.acceptedMid} ignored (duplicate or out of order) {st.submitted - st.acceptedMid} replays over foreign entries {st.rebases}"
  IO.println s!"replies {st.replies} without progress {st.repliesNoProgress} log entries {st.logTotal} polls {st.polls} mean log length at a poll {st.midLog / (max st.polls 1)}"
  IO.println s!"views checked {st.viewChecks} invalid {st.badViews}; nothing-lost checks {st.lostChecks} failed {st.lost}; convergence checks {st.convChecks} failed {st.diverged}"
  IO.println s!"hash {st.hash}"
  return (if st.badViews + st.lost + st.diverged == 0 then 0 else 1)
