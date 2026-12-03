module
public import LeanUI.Sync
public import LeanUI.Sync.Sequencer
public import LeanUI.Sync.Room
public import LeanUI.Sync.App
public import LeanUI.Testing.Harness
public import Together
/-!
# leanui-sync-tests: shared state by replay, simulated

    leanui-sync-tests [--long] [--seed N]

Fixed scenarios, then three randomized suites on the Together sheet, deterministic from the seed.
They run the compiled code; the theorems they echo are in `LeanUI/Proofs/Sync*.lean`.

The fixed scenarios:

* **formats**: the sheet's steps and codec; the text format of the round trips on fixed bodies
  and on random ones (message texts with line breaks, spaces, backslashes, control characters,
  non-ASCII and nothing at all, through request, reply and join); that a request carries a prefix
  of the queue, measured in bytes, and that the largest requests a tab builds fit the default
  limits.
* **room**: the pure functions of `LeanUI.Sync.Room` against hostile requests (an id nobody was
  given, a wrong secret, an old epoch, bodies that are malformed, too large or carry huge
  numbers, requests replayed and reordered, a tab far ahead or far behind), and at each limit
  (bytes of a body and of its messages, with characters of more than one byte; ids, log length,
  entries per reply, and whether a reply says that the log goes on beyond it).
* **forged request**: a request under another tab's id. Before requests carried a secret, one
  such request made that tab's pending change vanish. It is refused, and the victim's change
  reaches the log.
* **long offline**: a client with 1,100 pending messages catches up over several round trips;
  the real program, offline for 1,100 clicks, keeps `maxPending` of them, says that its queue is
  full, and catches up as well.
* **any text**: a second shared app whose messages are arbitrary text, through the real program,
  the format and the room; a message too long for any request is not queued.
* **contract**: a third shared app, for what the wrapper owes an app and the other two do not
  use: local state from the flags, several shared messages from one UI message, an update that
  reads the shared state, a UI message that stays in the tab, the bound of the queue in the
  middle of one event, a message that is too long at that bound.
* **scenarios**: two tabs through the real program by hand (double booking, when a request is
  issued and when it is not, a tab that is several replies behind, a tab that only listens while
  another one writes, a server that repeats itself, lies, a request that gets no answer, the idle
  stop, a room that starts over).
* **runtime**: the program under the real runtime (`LeanUI.start`) and the DOM model.

The randomized suites:

* **core**: rooms of six tabs on the proved functions (`Client.act`, `Client.outbox`,
  `Client.receive`) and both sequencers side by side (`Sequencer`, which a server runs, against
  the model `Server`), under a network that loses nothing but reorders, repeats and delays
  everything: ops arrive in any order, some several times; replies are slices taken at any time
  from any start (stale, overlapping, leaving a gap) and arrive in any order, some twice. A
  seventh id belongs to a tab that does not run the client: it submits ops of its own making,
  under its own id only (`Ev.inject` in the proofs). Every view any tab shows must keep the
  sheet's rule. At checkpoints: nothing a tab did is lost or doubled, the log holds each tab's
  messages once and in order, every screen is the replay of the prefix the tab has with its
  pending messages on top, a tab that is caught up with nothing pending shows the replay of the
  log, and delivering what is outstanding gets every tab there.
* **program**: tabs running the real `Together.program` (`Shared.program`: the round trips and
  the text format) against the room's functions, through a network that delays and reorders
  requests and responses, fails some requests, loses some responses after the room acted on
  them, delivers some responses a second time, answers some with an error page, and lets some
  requests hang with no answer at all, for long or for good. Now and then a tab's user turns its
  offline switch: while it is off, the tab must drop a `sync` response that still arrives, and
  it queues its user's clicks. One more id sends requests of its own making, under its own id
  and secret; and requests are forged under the tabs' ids, without their secrets, or for another
  epoch, or as garbage: each must be refused and leave the log alone. Every sheet a tab shows
  must keep the rule, no tab may have more requests unanswered than one, the ones it gave up and
  the responses that came twice, and a request must follow a `sync` response at once exactly
  when that response brought the tab entries it did not have and either says that the log goes
  on or leaves the tab with messages to send. (The queues stay far below `maxPending` here; the
  bound is the long-offline scenario's.) At checkpoints: nothing a tab's user did is lost or
  doubled on its screen, and its screen is the replay of the prefix it has with its pending
  messages on top; then, after a spell of fair delivery in which the requests that hang stay
  hanging, every tab must be caught up and show the replay of the log, with everything its user
  did in the log once and in order.
* **lies**: the real program fed arbitrary messages: clicks, ticks, and responses of any status
  with bodies no honest sequencer would send (entries nobody logged, wrong ids, wrong starts).
  Only the sheet's rule is checked (that is all `Together.Proofs.program_ok` promises), and that
  no response changes the id of a tab that has joined. A tab that gives its log up on the way (a
  `409` and a reply under another epoch are among the responses) drops every `sync` response
  from then on, so the suite goes on with a new tab in its place.

"The replay of the log" is computed by a fold written in this file (`replayFrom`), which takes
each entry's own sender and shares only the sheet's `step` and `dec` with the code under test.

Each suite prints counts of what it exercised, and the run fails if a count that a claim above
rests on is zero. The `hash` line covers every room's final sheet and log length, and the number
of replies the tabs of the last suite applied, to compare two builds of this program (a native
one and a wasm one, say).
-/
public section
open LeanUI LeanUI.Sync Together

/-! ## Helpers -/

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

/-- True `num` times in `den`. -/
def chance (num den : Nat) : SimM Bool := return (← below den) < num

def fnv (h : UInt64) (s : String) : UInt64 := s.foldl (fun h c => (h ^^^ c.toNat.toUInt64) * 1099511628211) h

/-- Failed checks: how many, and the first few. -/
structure Failures where
  count : Nat := 0
  first : Array String := #[]

def Failures.check (f : Failures) (ok : Bool) (what : String) : Failures :=
  if ok then f else { count := f.count + 1, first := if f.first.size < 5 then f.first.push what else f.first }

def b2n (b : Bool) : Nat := if b then 1 else 0

def expect (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError s!"FAILED: {what}")

def expectEq [BEq α] [ToString α] (got want : α) (what : String) : IO Unit :=
  unless got == want do throw (IO.userError s!"FAILED: {what}\n  got:  {got}\n  want: {want}")

/-- The sheet's rule (`Together.Proofs.Ok`), evaluated: nobody holds two seats, and no shift,
whatever its number, has more people than seats. -/
def okB (s : Seats.State) : Bool :=
  let hs := Seats.holders s
  hs.eraseDups.length == hs.length && s.seats.all fun (k, _) => (Seats.taken k s).length ≤ Seats.cap k

/-- The test's own replay: a fold written here, with each entry's own sender. It shares the
sheet's `step` and `dec` with the code under test, and neither `Machine.run` nor `Machine.wire`. -/
def replayFrom (s : Seats.State) (es : List (Nat × String)) : Seats.State :=
  es.foldl (fun s e => match Seats.dec e.2 with | some m => Seats.step e.1 m s | none => s) s

def replay (log : List (Nat × String)) : Seats.State := replayFrom {} log

instance : Inhabited (Client Seats.State String) := ⟨Client.new Seats.wire 0⟩
instance : Inhabited Response := ⟨{ ok := false, status := 0, body := "" }⟩

/-- Strings that do not decode as a message of the sheet. -/
def junk : Array String := #["", "x", "t", "t -1", "t 1 2", "l l", "c 1", "T 0", "t 0\nt 1", "\\n", " "]

/-- A shared message as a tab logs it: mostly takes (shift 4 does not exist), some leaves, now
and then a clear. -/
def genMsg : SimM String := do
  let k ← below 40
  if k == 0 then return Seats.enc .clear
  if k < 13 then return Seats.enc .leave
  return Seats.enc (.take (← below 5))

/-- A room as far as a test can compare two: epoch, log and ids. -/
def sameRoom (a b : Room) : Bool :=
  a.epoch == b.epoch && a.seq.log == b.seq.log && a.secrets == b.secrets && a.seq.next.size == b.seq.next.size

/-! ## The core: the proved functions under a hostile network -/
namespace Core

/-- A reply in flight. -/
structure Flight where
  /-- Index of the tab it is for. -/
  tab : Nat
  start : Nat
  entries : List (Nat × String)
  /-- The log's length when the slice was taken. -/
  logLen : Nat
  deriving Inhabited

structure Room where
  model : Server String := {}
  /-- The sequencer a server runs, fed the same submissions as the model. -/
  fast : Sequencer String := {}
  tabs : Array (Client Seats.State String)
  /-- Ghost: what each tab's user did. -/
  sent : Array (List String)
  /-- Ops in flight. -/
  ops : Array (Op String) := #[]
  replies : Array Flight := #[]
  /-- A mostly working network (odd rooms): most ops reach the sequencer at once and most replies
  arrive at once, with copies still arriving late. Even rooms get the hostile network only. -/
  healthy : Bool

def Room.new (n : Nat) (healthy : Bool) : Room :=
  { tabs := (Array.range n).map fun i => Client.new Seats.wire (i + 1), sent := Array.replicate n [], healthy }

structure Stats where
  rooms : Nat := 0
  events : Nat := 0
  /-- User actions, in hostile and in healthy rooms. -/
  actsHostile : Nat := 0
  actsHealthy : Nat := 0
  /-- Submissions the sequencer appended during the run (the flushes at checkpoints are on a copy
  and do not count), in hostile and in healthy rooms. -/
  acceptedHostile : Nat := 0
  acceptedHealthy : Nat := 0
  /-- Submissions it ignored: already in the log, or ahead of their predecessors. -/
  duplicates : Nat := 0
  early : Nat := 0
  /-- Ops the rogue tab made up under its own id: appended, and ignored. -/
  rogueAccepted : Nat := 0
  rogueIgnored : Nat := 0
  replies : Nat := 0
  /-- Replies that brought the tab new entries; of those, the ones taken from a log that has
  grown since, and the ones that overlapped what the tab already had. -/
  used : Nat := 0
  staleUsed : Nat := 0
  overlapUsed : Nat := 0
  /-- Replies ignored because they would leave a gap. -/
  gaps : Nat := 0
  /-- Replies that put other tabs' entries under pending messages. -/
  replays : Nat := 0
  views : Nat := 0
  checkpoints : Nat := 0
  /-- Tabs found caught up with nothing pending at a checkpoint, before the flush. -/
  caughtUp : Nat := 0
  /-- Log entries that changed the sheet when replayed, and entries that did nothing. -/
  effective : Nat := 0
  noops : Nat := 0
  fails : Failures := {}
  hash : UInt64 := 14695981039346656037

def Stats.check (st : Stats) (ok : Bool) (what : String) : Stats := { st with fails := st.fails.check ok what }

/-- A view some tab shows now: it must keep the rule. -/
def Stats.view (st : Stats) (c : Client Seats.State String) : Stats :=
  { st with views := st.views + 1 }.check (okB (c.view Seats.wire)) s!"tab {c.id} shows an invalid sheet"

/-- The id of the tab that does not run the client. -/
def Room.rogue (room : Room) : Nat := room.tabs.size + 1

/-- An op reaches both sequencers. -/
def submit (room : Room) (st : Stats) (op : Op String) : Room × Stats :=
  let next := room.fast.next.getD op.client 0
  let fast := room.fast.submit op
  let model := room.model.submit op
  let st :=
    if op.client == room.rogue then
      if op.seq == next then { st with rogueAccepted := st.rogueAccepted + 1 } else { st with rogueIgnored := st.rogueIgnored + 1 }
    else if op.seq == next then
      if room.healthy then { st with acceptedHealthy := st.acceptedHealthy + 1 } else { st with acceptedHostile := st.acceptedHostile + 1 }
    else if op.seq < next then { st with duplicates := st.duplicates + 1 }
    else { st with early := st.early + 1 }
  let st := st.check (fast.log.size == room.fast.log.size + b2n (op.seq == next) && model.log.length == fast.log.size)
    "the sequencer and the model disagree on a submission"
  ({ room with fast, model }, st)

/-- A reply reaches its tab. -/
def arrive (room : Room) (st : Stats) (fl : Flight) : Room × Stats :=
  let c := room.tabs[fl.tab]!
  let c' := c.receive Seats.wire fl.start fl.entries
  let used := c'.seen > c.seen
  let foreign := (c'.seen - c.seen) - (c'.acked - c.acked)
  let st := { st with
    replies := st.replies + 1, used := st.used + b2n used,
    staleUsed := st.staleUsed + b2n (used && room.fast.log.size > fl.logLen),
    overlapUsed := st.overlapUsed + b2n (used && fl.start < c.seen),
    gaps := st.gaps + b2n (fl.start > c.seen),
    replays := st.replays + b2n (foreign > 0 && !c'.pending.isEmpty) }
  ({ room with tabs := room.tabs.set! fl.tab c' }, st.view c')

def step (room : Room) (st : Stats) : SimM (Room × Stats) := do
  let i ← below room.tabs.size
  let c := room.tabs[i]!
  let st := { st with events := st.events + 1 }
  let kind ← below 20
  if kind < 6 then
    -- the user acts: it shows at once
    let m ← if (← chance 1 20) then (do pure junk[(← below junk.size)]!) else genMsg
    let c := c.act m
    let op := c.outbox.getLast!
    let room := { room with tabs := room.tabs.set! i c, sent := room.sent.modify i (· ++ [m]) }
    let st := { st with actsHostile := st.actsHostile + b2n (!room.healthy), actsHealthy := st.actsHealthy + b2n room.healthy }.view c
    if room.healthy && (← chance 85 100) then
      -- as a round trip does: all that is pending, in order; sometimes a copy arrives again later
      let (room, st) := c.outbox.foldl (fun (room, st) op => submit room st op) (room, st)
      return ((if (← chance 1 4) then { room with ops := room.ops.push op } else room), st)
    else
      -- the op is on its way, sometimes twice
      let ops := room.ops.push op
      return ({ room with ops := if (← chance 1 4) then ops.push op else ops }, st)
  else if kind == 6 then
    -- the tab sends again everything that is pending
    return ({ room with ops := room.ops ++ c.outbox.toArray }, st)
  else if kind == 7 then
    -- the rogue tab submits an op of its own making, under its own id: a sequence number at or
    -- near the one the sequencer expects, a message of any kind
    let next := room.fast.next.getD room.rogue 0
    let seq ← match (← below 4) with
      | 0 => pure next
      | 1 => pure (next + 1)
      | 2 => pure (next - 1)
      | _ => below (next + 3)
    let msg ← if (← chance 1 4) then (do pure junk[(← below junk.size)]!) else genMsg
    return submit room st { client := room.rogue, seq, msg }
  else if kind < 14 then
    -- the network delivers up to four ops in flight: each time, three times in four the oldest,
    -- else any; one time in four it keeps a copy to deliver again
    let mut room := room
    let mut st := st
    for _ in [0:4] do
      if room.ops.isEmpty then break
      let j ← if (← chance 3 4) then pure 0 else below room.ops.size
      let op := room.ops[j]!
      if !(← chance 1 4) then room := { room with ops := room.ops.eraseIdxIfInBounds j }
      (room, st) := submit room st op
    return (room, st)
  else if kind < 18 then
    -- the tab asks for a slice: mostly from where it is, sometimes from earlier, sometimes past a gap
    let pick ← below 6
    let start ← if pick == 0 then below (c.seen + 1) else if pick == 1 then (do pure (c.seen + 1 + (← below 3))) else pure c.seen
    let len ← below 40
    let entries := room.fast.slice start len
    let st := st.check (entries == room.model.slice start len) "the sequencer's slice is not the model's"
    let fl : Flight := { tab := i, start, entries, logLen := room.fast.log.size }
    if room.healthy && (← chance 80 100) then
      -- the reply arrives at once, and sometimes a copy arrives again later
      let (room, st) := arrive room st fl
      return ((if (← chance 1 4) then { room with replies := room.replies.push fl } else room), st)
    return ({ room with replies := room.replies.push fl }, st)
  else
    -- up to three replies in flight arrive: any order, one time in four kept to arrive again
    let mut room := room
    let mut st := st
    for _ in [0:3] do
      if room.replies.isEmpty then break
      let j ← below room.replies.size
      let fl := room.replies[j]!
      if !(← chance 1 4) then room := { room with replies := (room.replies.set! j room.replies.back!).pop }
      (room, st) := arrive room st fl
    return (room, st)

/-- What must hold at any moment, whatever is in flight; then, on a copy, that a caught-up state
can be reached. -/
def checkpoint (room : Room) (st : Stats) : Stats := Id.run do
  let log := room.model.log
  let mut st := { st with checkpoints := st.checkpoints + 1 }.check (room.fast.log.toList == log)
    "the sequencer's log is not the model's"
  let truth := replay log
  for i in [0:room.tabs.size] do
    let c := room.tabs[i]!
    let sent := room.sent[i]!
    let own := (log.filter (·.1 == c.id)).map (·.2)
    st := st.check (((log.take c.seen).filter (·.1 == c.id)).map (·.2) ++ c.pending == sent)
      s!"tab {c.id}: its confirmed and pending messages are not what its user did"
    st := st.check (own == sent.take own.length)
      s!"tab {c.id}: its log entries are not its first messages, once and in order"
    st := st.check ((c.view Seats.wire).seats == (replayFrom {} (log.take c.seen ++ c.pending.map fun m => (c.id, m))).seats)
      s!"tab {c.id}: its screen is not the replay of its prefix with its pending messages on top"
    if c.seen == log.length && c.pending.isEmpty then
      st := { st with caughtUp := st.caughtUp + 1 }.check ((c.view Seats.wire).seats == truth.seats)
        s!"tab {c.id} is caught up with nothing pending and does not show the replay of the log"
  -- deliver what is outstanding, in order; then every tab receives the whole log
  let mut model := room.model
  for c in room.tabs do
    model := c.outbox.foldl Server.submit model
  let truth := replay model.log
  for i in [0:room.tabs.size] do
    let c := room.tabs[i]!.receive Seats.wire 0 model.log
    st := st.check (c.pending.isEmpty && c.seen == model.log.length && (c.view Seats.wire).seats == truth.seats &&
        (model.log.filter (·.1 == c.id)).map (·.2) == room.sent[i]!)
      s!"tab {c.id} is not caught up after delivering what was outstanding"
  return st

/-- End of a room: how many log entries did something, and the hash. -/
def finish (room : Room) (st : Stats) : Stats := Id.run do
  let mut st := st
  let mut s : Seats.State := {}
  for e in room.model.log do
    let s' := replayFrom s [e]
    st := if s'.seats == s.seats then { st with noops := st.noops + 1 } else { st with effective := st.effective + 1 }
    s := s'
  return { st with rooms := st.rooms + 1, hash := fnv (fnv st.hash s.render) (toString room.model.log.length) }

def runRoom (events : Nat) (healthy : Bool) (st : Stats) : SimM Stats := do
  let mut room := Room.new 6 healthy
  let mut st := st
  for e in [0:events] do
    (room, st) ← step room st
    if (e + 1) % (events / 4) == 0 then st := checkpoint room st
  return finish room st

def run (rooms events : Nat) : SimM Stats := do
  let mut st : Stats := {}
  for k in [0:rooms] do
    st ← runRoom events (k % 2 == 1) st
  return st

/-- The counts the suite's claims rest on: each must be positive. -/
def Stats.exercised (st : Stats) : List (String × Nat) :=
  [("ops accepted in hostile rooms", st.acceptedHostile), ("ops accepted in healthy rooms", st.acceptedHealthy),
   ("duplicates ignored", st.duplicates), ("early ops ignored", st.early),
   ("ops of the rogue tab accepted", st.rogueAccepted), ("ops of the rogue tab ignored", st.rogueIgnored),
   ("replays over other tabs' entries", st.replays), ("stale replies used", st.staleUsed),
   ("overlapping replies used", st.overlapUsed), ("replies ignored for a gap", st.gaps),
   ("tabs caught up at a checkpoint", st.caughtUp), ("log entries that changed the sheet", st.effective),
   ("log entries that did nothing", st.noops)]

def Stats.report (st : Stats) : IO Unit := do
  IO.println s!"  {st.rooms} rooms, {st.events} events, {st.effective + st.noops} log entries ({st.effective} changed the sheet, {st.noops} did nothing)"
  IO.println s!"  hostile rooms: {st.actsHostile} user actions, {st.acceptedHostile} ops accepted; healthy rooms: {st.actsHealthy} and {st.acceptedHealthy}"
  IO.println s!"  submissions ignored: {st.duplicates} duplicates, {st.early} early; the rogue tab: {st.rogueAccepted} ops accepted, {st.rogueIgnored} ignored"
  IO.println s!"  replies {st.replies}: {st.used} brought new entries ({st.staleUsed} of them stale, {st.overlapUsed} overlapping), {st.gaps} ignored for a gap, {st.replays} replays over other tabs' entries"
  IO.println s!"  views checked {st.views}; checkpoints {st.checkpoints}, with {st.caughtUp} tabs caught up before the flush; failed checks {st.fails.count}"

end Core

/-! ## The real program against the room, over the text format -/
namespace Prog

/-- A request in flight, with the message its response becomes. -/
structure Req (ι : Type) where
  tab : Nat
  url : String
  body : String
  k : Response → Sync.Msg ι
  /-- Ghost: the step at which the request left for the room, and so the step at which its
  response was put on its way back. -/
  born : Nat := 0

instance {ι : Type} : Inhabited (Req ι) := ⟨{ tab := 0, url := "", body := "", k := fun _ => .tick }⟩

/-- The requests a command starts. -/
partial def fetches {ι : Type} (tab : Nat) : Cmd (Sync.Msg ι) → Array (Req ι) → Array (Req ι)
  | .fetch r k, acc => acc.push { tab, url := r.url, body := r.body, k }
  | .batch cs, acc => cs.foldl (fun acc c => fetches tab c acc) acc
  | _, acc => acc

def ok (body : String) : Response := { ok := true, status := 200, body }
def failure (status : Nat) (body : String := "") : Response := { ok := false, status, body }

/-- A request reaches the room, as through the route: `join` and `sync` are `Room.step` on the
room, answered with the status and the body the route sends (`Answer.status`, `Answer.body`;
`tests/Server.lean` checks the route), and any other URL is not found. `secret`: what a join
hands out. -/
def route (lim : Limits) (room : Room) (url body : String) (secret : Nat) : Room × Response :=
  let answer (r : Room × Answer) : Room × Response :=
    (r.1, { ok := r.2.status == 200, status := r.2.status, body := r.2.body })
  if url == "join" then answer (room.step lim (.join secret))
  else if url == "sync" then answer (room.step lim (.sync body))
  else (room, failure 404)

/-! ### One tab of any shared app, on a perfect network -/

/-- A perfect network for one tab of any shared app: every request the program has issued is
answered by the room at once and its response is fed back, until the program issues no more.
Returns the room, the tab, and the URLs it asked. A program that keeps asking fails the test: on
this network every answer comes at once, so a request that follows an answer with nothing in it
would follow it for ever. -/
def drive {σ μ L ι : Type} (app : Shared σ μ L ι) (lim : Limits) (room : Room) (m : Sync.Model σ L)
    (cmd : Cmd (Sync.Msg ι)) : IO (Room × Sync.Model σ L × Array String) := do
  let mut room := room
  let mut m := m
  let mut queue := fetches 0 cmd #[]
  let mut urls := #[]
  for _ in [0:2000] do
    let some r := queue[urls.size]? | return (room, m, urls)
    let (room', resp) := route lim room r.url r.body (7000 + room.secrets.size)
    let (m', cmd) := app.program.update (r.k resp) m
    room := room'
    m := m'
    queue := fetches 0 cmd queue
    urls := urls.push r.url
  throw (IO.userError "FAILED: the program issued 2,000 requests in a row on a network that answers at once")

/-- One message for the tab, then the perfect network. -/
def tell {σ μ L ι : Type} (app : Shared σ μ L ι) (lim : Limits) (room : Room) (m : Sync.Model σ L)
    (msg : Sync.Msg ι) : IO (Room × Sync.Model σ L × Array String) :=
  let (m, cmd) := app.program.update msg m
  drive app lim room m cmd

/-- A new tab, joined. -/
def open_ {σ μ L ι : Type} (app : Shared σ μ L ι) (lim : Limits) (room : Room) (flags : String := "") :
    IO (Room × Sync.Model σ L) := do
  let (m, cmd) := app.program.init flags
  let (room, m, _) ← drive app lim room m cmd
  return (room, m)

/-! ### Rooms of tabs on a network with faults -/

abbrev Tab := Sync.Model Seats.State (Option Nat)

instance : Inhabited Tab := ⟨(Together.program.init "").1⟩

/-- The sequencer's side: the room, and what it did with the messages it was sent. -/
structure Srv where
  lim : Limits
  room : Room
  /-- Messages the room appended to the log, and messages it ignored (sent again, or early). -/
  accepted : Nat := 0
  ignored : Nat := 0

/-- One request. `secret`: what a join would hand out. -/
def Srv.answer (sv : Srv) (r : Req Ui) (secret : Nat) : Srv × Response :=
  let (room, resp) := route sv.lim sv.room r.url r.body secret
  let grew := if room.epoch == sv.room.epoch then room.seq.log.size - sv.room.seq.log.size else 0
  -- the messages of a sync request that was admitted
  let carried := if r.url == "sync" && resp.ok then ((Proto.decodeRequest r.body).map (·.msgs.length)).getD 0 else 0
  ({ sv with room, accepted := sv.accepted + grew, ignored := sv.ignored + (carried - grew) }, resp)

structure World where
  srv : Srv
  tabs : Array Tab
  /-- Ghost: the shared messages each tab's program accepted from its user. -/
  sent : Array (List String)
  toServer : Array (Req Ui) := #[]
  toTab : Array (Req Ui × Response) := #[]
  /-- Requests that hang on their way to the room: no response and no error. Each with the number
  of requests its tab had given up when it stalled. -/
  stalled : Array (Req Ui × Nat) := #[]
  /-- Ghost: how many requests each tab has given up. -/
  gaveUp : Array Nat
  /-- Copies of responses that were delivered: each may arrive once more, late. -/
  echo : Array (Req Ui × Response) := #[]
  /-- Ghost: how many responses each tab has received a second time. -/
  echoed : Array Nat
  /-- An id that does not run the program, with its secret. -/
  rogue : Proto.Join := { id := 0, secret := 0, epoch := 0 }

/-- How many requests of tab `i` have no response delivered yet. -/
def World.unanswered (w : World) (i : Nat) : Nat :=
  (w.toServer.filter (·.tab == i)).size + (w.toTab.filter (·.1.tab == i)).size +
    (w.stalled.filter (·.1.tab == i)).size

structure Stats where
  worlds : Nat := 0
  steps : Nat := 0
  acts : Nat := 0
  requests : Nat := 0
  /-- Requests that failed before the room saw them; responses lost after it acted; responses
  replaced by an error page. -/
  failedBefore : Nat := 0
  lostAfter : Nat := 0
  errorPages : Nat := 0
  /-- Responses that reached their tab a second time. -/
  repeated : Nat := 0
  /-- Requests that followed a `sync` response at once. -/
  followed : Nat := 0
  /-- Deliveries that overtook an older one: a request taken up while one issued before it was
  still on its way to the room, and a response that reached its tab while one put on its way
  back before it was still on its way. -/
  overtook : Nat := 0
  /-- What tabs did while their offline switch was off: `sync` responses that still arrived and
  were dropped, and clicks that were queued. -/
  droppedOff : Nat := 0
  clicksOff : Nat := 0
  /-- `sync` responses that brought their tab new entries: the ones that said the log goes on, to
  a tab with nothing pending; the ones that said the log ends, to a tab that still had messages
  to send; the ones that said the log goes on, to a tab that still had messages to send; and the
  ones that said the log ends and left nothing to send. -/
  forMore : Nat := 0
  forPending : Nat := 0
  forBoth : Nat := 0
  atEnd : Nat := 0
  /-- `sync` responses that carried entries of which their tab had every one, and how many of
  those said that the log goes on. -/
  known : Nat := 0
  knownMore : Nat := 0
  /-- Requests that stalled on their way to the room; requests the tabs gave up; stalled requests
  that moved on and were answered after their tab had given a request up. -/
  stalled : Nat := 0
  gaveUp : Nat := 0
  late : Nat := 0
  accepted : Nat := 0
  ignored : Nat := 0
  /-- Requests the rogue id made up under its own id and secret, and its entries in the logs. -/
  rogueRequests : Nat := 0
  rogueEntries : Nat := 0
  /-- Requests that had to be refused, and were: under a tab's id without its secret, for
  another epoch, and bodies that are not requests. -/
  forged : Nat := 0
  otherEpoch : Nat := 0
  garbage : Nat := 0
  /-- Summed over the tabs at the end of a world, as the program counts them: replies applied,
  replays over other tabs' entries, failed requests. -/
  syncs : Nat := 0
  replays : Nat := 0
  errors : Nat := 0
  views : Nat := 0
  checkpoints : Nat := 0
  /-- Tabs whose screen was compared with the replay of their prefix and pending messages while
  messages were pending. -/
  optimistic : Nat := 0
  /-- Rounds of fair delivery the checkpoints needed, in total, and the longest spell. -/
  rounds : Nat := 0
  longest : Nat := 0
  logTotal : Nat := 0
  fails : Failures := {}
  hash : UInt64 := 14695981039346656037

def Stats.check (st : Stats) (ok : Bool) (what : String) : Stats := { st with fails := st.fails.check ok what }

/-- Does the first row of a reply's body say that the log goes on? Read here, without the decoder
under test. -/
def saysMore (body : String) : Bool := (((body.splitOn "\n").headD "").splitOn " ")[2]? == some "1"

/-- One message for tab `i`: the program's `update`, the requests it starts, and the sheet it
shows afterwards, which must keep the rule. -/
def feed (w : World) (st : Stats) (i : Nat) (msg : Together.Msg) : World × Stats :=
  let m := w.tabs[i]!
  let (m', cmd) := Together.program.update msg m
  let toServer := fetches i cmd w.toServer
  -- a click the program took as a shared message is at the end of its pending queue
  let sent := match msg with
    | .ui _ => w.sent.modify i (· ++ m'.client.pending.drop m.client.pending.length)
    | _ => w.sent
  -- on a tick, the requests a tab counts as failed are the ones it gives up
  let gave := match msg with
    | .tick => m'.errors - m.errors
    | _ => 0
  let asked := toServer.size - w.toServer.size
  let st := { st with views := st.views + 1, requests := st.requests + asked, gaveUp := st.gaveUp + gave }
  -- with its switch off a tab queues a click, and drops a `sync` response that still arrives
  let dropped := !m.online && msg matches .synced _
  let st := { st with clicksOff := st.clicksOff + b2n (!m.online && m'.client.pending.length > m.client.pending.length),
                      droppedOff := st.droppedOff + b2n dropped }.check
    (!dropped || (m'.client.seen == m.client.seen && m'.syncs == m.syncs && m'.errors == m.errors && !m'.lost))
    s!"tab {i}: its switch is off, and a response that arrived was not dropped"
  -- a request follows a sync response at once exactly when the response brought the tab entries
  -- it did not have and there is more to do: the reply says that the log goes on, or the tab
  -- still has messages to send (a tab that is paused, or whose log is lost, asks nothing)
  let news := m'.client.seen > m.client.seen
  let st := match msg with
    | .synced r =>
      let more := saysMore r.body
      let pending := !m'.client.pending.isEmpty
      let free := news && !m'.lost && !m'.paused
      let known := match (if r.ok then Proto.decodeReply r.body else none) with
        | some rep => m.online && rep.epoch == m.epoch && !rep.entries.isEmpty && !news
        | none => false
      { st with followed := st.followed + asked, forMore := st.forMore + b2n (free && more && !pending),
                forPending := st.forPending + b2n (free && !more && pending), forBoth := st.forBoth + b2n (free && more && pending),
                atEnd := st.atEnd + b2n (free && !more && !pending),
                known := st.known + b2n known, knownMore := st.knownMore + b2n (known && more) }.check
        (asked == b2n (free && (more || pending)))
        s!"tab {i}: a request followed a response that brought nothing new or left nothing to do, or none followed one that brought entries and left more to do"
    | _ => st
  let w := { w with tabs := w.tabs.set! i m', sent, toServer, gaveUp := w.gaveUp.modify i (· + gave) }
  (w, (st.check (okB (Together.app.shown m')) s!"tab {i} shows an invalid sheet").check
        (w.unanswered i ≤ 1 + w.gaveUp[i]! + w.echoed[i]!)
        s!"tab {i} has more requests unanswered than one, the ones it gave up and the responses that came twice")

def World.new (lim : Limits) (epoch n : Nat) (st : Stats) : World × Stats := Id.run do
  let mut w : World := { srv := { lim, room := { epoch } }, tabs := #[], sent := Array.replicate n [],
                         gaveUp := Array.replicate n 0, echoed := Array.replicate n 0 }
  let mut st := st
  for i in [0:n] do
    let (m, cmd) := Together.program.init ""
    w := { w with tabs := w.tabs.push m, toServer := fetches i cmd w.toServer }
    st := { st with views := st.views + 1 }.check (okB (Together.app.shown m)) "a tab starts with an invalid sheet"
  return (w, st)

/-- A request reaches the room. -/
def serve (w : World) (r : Req Ui) (secret : Nat) : World × Response :=
  let (srv, resp) := w.srv.answer r secret
  ({ w with srv }, resp)

/-- A click: mostly "Take a seat" (shift 4 does not exist), sometimes "Leave", now and then
"Clear the sheet". -/
def click : SimM Together.Msg := do
  let k ← below 40
  if k == 0 then return .ui .clear
  if k < 13 then return .ui .leave
  return .ui (.take (← below 5))

/-- A number of up to 124 bits, as a secret would be. -/
def genSecret : SimM Nat := do return ((← below (2 ^ 62)) * 2 ^ 62 + (← below (2 ^ 62))) * 1024 + (← below 1024)

/-- A request nobody may make: under a tab's id without its secret, or with its id and secret for
another epoch, or a body that is not a request. It must be refused with the right status and
leave the room as it is. -/
def forgery (w : World) (st : Stats) : SimM (World × Stats) := do
  let i ← below w.tabs.size
  let m := w.tabs[i]!
  let epoch := w.srv.room.epoch
  let next := w.srv.room.seq.next.getD m.client.id 0
  let q : Proto.Request := { epoch, id := m.client.id, secret := m.secret, start := ← below (w.srv.room.seq.log.size + 2),
                             firstSeq := next, msgs := [← genMsg] }
  let kind ← below 4
  if kind < 2 && !m.joined then return (w, st)
  let (body, status) ← match kind with
    | 0 => do
      let wrong ← match (← below 4) with
        | 0 => pure w.rogue.secret
        | 1 => pure (m.secret + 1)
        | 2 => pure 0
        | _ => genSecret
      pure (Proto.encodeRequest { q with secret := wrong }, 403)
    | 1 => do pure (Proto.encodeRequest { q with epoch := if (← chance 1 2) then epoch + 1 else epoch - 1 }, 409)
    | _ => do
      let texts := #["", "<html>502 Bad Gateway</html>", s!"{epoch} {m.client.id}", s!"{epoch} {m.client.id} x 0 0",
                     s!"{epoch} {m.client.id} {m.secret} 0 0\nt 0", "-1 1 1 0 0"]
      pure (texts[(← below texts.size)]!, 400)
  let before := w.srv.room
  let (w, resp) := serve w { tab := w.tabs.size, url := "sync", body, k := fun _ => .tick } 0
  let st := st.check (resp.status == status && sameRoom w.srv.room before)
    s!"a request that had to be refused with {status} was answered {resp.status}, or changed the room"
  return (w, match kind with
    | 0 => { st with forged := st.forged + 1 }
    | 1 => { st with otherEpoch := st.otherEpoch + 1 }
    | _ => { st with garbage := st.garbage + 1 })

def step (w : World) (st : Stats) : SimM (World × Stats) := do
  let st := { st with steps := st.steps + 1 }
  let i ← below w.tabs.size
  let kind ← below 100
  if kind < 22 then return feed w { st with acts := st.acts + 1 } i (← click)
  else if kind < 42 then return feed w st i .tick
  else if kind < 44 then return feed w st i (.online !w.tabs[i]!.online)
  else if kind < 46 then
    -- the rogue id sends a request of its own making, under its own id and secret: any position,
    -- a first sequence number at or near the one the sequencer expects, messages of any kind,
    -- line breaks included (its response goes nowhere)
    let next := w.srv.room.seq.next.getD w.rogue.id 0
    let firstSeq ← match (← below 3) with
      | 0 => pure next
      | 1 => pure (next + 1)
      | _ => below (next + 2)
    let mut msgs := []
    for _ in [0:(← below 3) + 1] do
      msgs := msgs ++ [← (do if (← chance 1 4) then pure junk[(← below junk.size)]! else genMsg)]
    let body := Proto.encodeRequest { epoch := w.rogue.epoch, id := w.rogue.id, secret := w.rogue.secret,
                                      start := ← below (w.srv.room.seq.log.size + 2), firstSeq, msgs }
    let (w, _) := serve w { tab := w.tabs.size, url := "sync", body, k := fun _ => .tick } 0
    return (w, { st with rogueRequests := st.rogueRequests + 1 })
  else if kind < 48 then forgery w st
  else if kind < 70 then
    -- a request reaches the room (two times in three the oldest), or fails on the way
    if w.toServer.isEmpty then return (w, st)
    let j ← if (← chance 2 3) then pure 0 else below w.toServer.size
    -- `toServer` is in the order the requests were issued: any but its first overtakes an older one
    let r := { w.toServer[j]! with born := st.steps }
    let st := { st with overtook := st.overtook + b2n (j > 0) }
    let w := { w with toServer := w.toServer.eraseIdxIfInBounds j }
    if (← chance 1 20) then return ({ w with toTab := w.toTab.push (r, failure 0) }, { st with failedBefore := st.failedBefore + 1 })
    -- or it hangs: no response and no error, for long or for good
    if (← chance 1 60) then return ({ w with stalled := w.stalled.push (r, w.gaveUp[r.tab]!) }, { st with stalled := st.stalled + 1 })
    let (w, resp) := serve w r (← genSecret)
    -- the response may be lost on the way back, or be an error page from something in between
    let fault ← below 40
    if fault < 2 then return ({ w with toTab := w.toTab.push (r, failure 0) }, { st with lostAfter := st.lostAfter + 1 })
    if fault == 2 then return ({ w with toTab := w.toTab.push (r, failure 502 "<html>502 Bad Gateway</html>") }, { st with errorPages := st.errorPages + 1 })
    if fault == 3 then return ({ w with toTab := w.toTab.push (r, ok "<html>Please log in</html>") }, { st with errorPages := st.errorPages + 1 })
    return ({ w with toTab := w.toTab.push (r, resp) }, st)
  else if kind < 98 then
    -- a response reaches its tab: any order. One time in twenty a copy stays on the way
    if w.toTab.isEmpty then return (w, st)
    let j ← below w.toTab.size
    let (r, resp) := w.toTab[j]!
    let st := { st with overtook := st.overtook + b2n (w.toTab.any (·.1.born < r.born)) }
    let echo := if (← chance 1 20) then w.echo.push (r, resp) else w.echo
    return feed { w with toTab := (w.toTab.set! j w.toTab.back!).pop, echo } st r.tab (r.k resp)
  else if kind == 98 then
    -- a response arrives a second time: its tab has moved on since
    if w.echo.isEmpty then return (w, st)
    let j ← below w.echo.size
    let (r, resp) := w.echo[j]!
    let w := { w with echo := w.echo.eraseIdxIfInBounds j, echoed := w.echoed.modify r.tab (· + 1) }
    return feed w { st with repeated := st.repeated + 1 } r.tab (r.k resp)
  else
    -- a request that hung moves on after all: it reaches the room now, and its answer goes back
    -- to a tab that may have given it up long ago
    if w.stalled.isEmpty then return (w, st)
    let j ← below w.stalled.size
    let (r, gave) := w.stalled[j]!
    let w := { w with stalled := w.stalled.eraseIdxIfInBounds j }
    let st := { st with late := st.late + b2n (w.gaveUp[r.tab]! > gave) }
    let (w, resp) := serve w r (← genSecret)
    return ({ w with toTab := w.toTab.push ({ r with born := st.steps }, resp) }, st)

def World.settled (w : World) : Bool :=
  w.tabs.all fun m => m.joined && m.client.pending.isEmpty && m.client.seen == w.srv.room.seq.log.size

/-- A spell of fair delivery: every tab online; then, round after round, every request that has
not stalled reaches the room, every response reaches its tab, and every tab has some input from
its user (so that it does not stop asking) and ticks. A request that stalled stays stalled (its
tab has to give it up, which takes ten ticks), and no response arrives twice. A tab that is
behind gets `maxReply` entries a round. `false` if the tabs are not all caught up after `rounds`
rounds. -/
def settle (w : World) (st : Stats) (rounds : Nat := 60) : World × Stats × Bool := Id.run do
  let mut w := w
  let mut st := st
  for i in [0:w.tabs.size] do
    (w, st) := feed w st i (.online true)
  for round in [0:rounds] do
    st := { st with rounds := st.rounds + 1 }
    let reqs := w.toServer
    w := { w with toServer := #[] }
    for r in reqs do
      let (w', resp) := serve w r (900000 + 1000 * round + w.srv.room.secrets.size)
      w := { w' with toTab := w'.toTab.push (r, resp) }
    let resps := w.toTab
    w := { w with toTab := #[] }
    for (r, resp) in resps do
      if r.tab < w.tabs.size then (w, st) := feed w st r.tab (r.k resp)
    if w.settled then return (w, { st with longest := max st.longest (round + 1) }, true)
    for i in [0:w.tabs.size] do
      (w, st) := feed w st i (.ui .resume)
      (w, st) := feed w st i .tick
  return (w, st, false)

/-- Mid-flight: nothing a tab's user did is lost or doubled on its screen, and the screen is the
replay of the prefix the tab has with its pending messages on top. Then, after a spell of fair
delivery: every tab is caught up, shows the replay of the log, and finds everything its user did
in the log, once and in order. -/
def checkpoint (w : World) (st : Stats) : World × Stats := Id.run do
  let mut st := { st with checkpoints := st.checkpoints + 1 }
  let log := w.srv.room.seq.log.toList
  for i in [0:w.tabs.size] do
    let m := w.tabs[i]!
    let c := m.client
    st := st.check (!m.lost) s!"tab {i} gave the log up for lost"
    st := st.check (((log.take c.seen).filter (·.1 == c.id)).map (·.2) ++ c.pending == w.sent[i]!)
      s!"tab {i}: its confirmed and pending messages are not what its user did"
    st := { st with optimistic := st.optimistic + b2n (!c.pending.isEmpty) }.check
      ((Together.app.shown m).seats == (replayFrom {} (log.take c.seen ++ c.pending.map fun x => (c.id, x))).seats)
      s!"tab {i}: its screen is not the replay of its prefix with its pending messages on top"
  let (w, st', settled) := settle w st
  st := st'.check settled "the tabs are not all caught up after 60 rounds of fair delivery"
  let log := w.srv.room.seq.log.toList
  let truth := replay log
  for i in [0:w.tabs.size] do
    let m := w.tabs[i]!
    st := st.check ((Together.app.shown m).seats == truth.seats) s!"tab {i} is caught up and does not show the replay of the log"
    st := st.check ((log.filter (·.1 == m.client.id)).map (·.2) == w.sent[i]!)
      s!"tab {i}: the log does not hold what its user did, once and in order"
  return (w, st)

/-- The limits of the randomized rooms: short replies, so that a tab that is behind needs several
round trips. -/
def limits : Limits := { maxReply := 8 }

def runWorld (epoch steps : Nat) (st : Stats) : SimM Stats := do
  let (w, st) := World.new limits epoch 5 st
  -- the rogue joins first, by a request of its own; the five tabs get the next ids
  let rogueSecret ← genSecret
  let (room, _) := w.srv.room.join limits rogueSecret
  let mut w := { w with srv := { w.srv with room }, rogue := { id := 1, secret := rogueSecret, epoch } }
  let mut st := st
  for e in [0:steps] do
    (w, st) ← step w st
    if (e + 1) % (steps / 4) == 0 then (w, st) := checkpoint w st
  for m in w.tabs do
    st := { st with syncs := st.syncs + m.syncs, replays := st.replays + m.replays, errors := st.errors + m.errors }
  let log := w.srv.room.seq.log.toList
  st := st.check (w.srv.room.epoch == epoch) "a room of the randomized suite started over"
  return { st with worlds := st.worlds + 1, accepted := st.accepted + w.srv.accepted, ignored := st.ignored + w.srv.ignored,
                   rogueEntries := st.rogueEntries + (log.filter (·.1 == w.rogue.id)).length,
                   logTotal := st.logTotal + log.length,
                   hash := fnv (fnv st.hash (replay log).render) (toString log.length) }

def run (worlds steps : Nat) : SimM Stats := do
  let mut st : Stats := {}
  for k in [0:worlds] do
    st ← runWorld (1000 + k) steps st
  return st

/-- The counts the suite's claims rest on: each must be positive. -/
def Stats.exercised (st : Stats) : List (String × Nat) :=
  [("ops accepted", st.accepted), ("ops sent again and ignored", st.ignored),
   ("requests that failed on the way", st.failedBefore), ("responses lost after the room acted", st.lostAfter),
   ("responses that arrived twice", st.repeated), ("deliveries that overtook an older one", st.overtook),
   ("responses dropped by a tab whose switch was off", st.droppedOff), ("clicks queued by a tab whose switch was off", st.clicksOff),
   ("requests that followed a response at once", st.followed),
   ("responses followed that said the log goes on, with messages left to send", st.forBoth),
   ("responses followed because they said the log goes on, with nothing pending", st.forMore),
   ("responses followed because messages were left to send, though they said the log ends", st.forPending),
   ("responses with new entries that were not followed: the log ends and nothing is pending", st.atEnd),
   ("responses with entries their tab already had", st.known),
   ("responses with entries their tab already had that said the log goes on", st.knownMore),
   ("error pages", st.errorPages), ("requests that stalled", st.stalled), ("requests given up", st.gaveUp),
   ("stalled requests answered after their tab had given one up", st.late),
   ("replays over other tabs' entries", st.replays), ("failed requests counted by the tabs", st.errors),
   ("log entries of the rogue id", st.rogueEntries), ("forged requests refused", st.forged),
   ("requests for another epoch refused", st.otherEpoch), ("garbage refused", st.garbage),
   ("screens compared with pending messages on top", st.optimistic)]

def Stats.report (st : Stats) : IO Unit := do
  IO.println s!"  {st.worlds} rooms of 5 tabs, {st.steps} steps, {st.acts} clicks, {st.requests} requests, {st.logTotal} log entries"
  IO.println s!"  ops accepted {st.accepted}, sent again and ignored {st.ignored}; requests failed on the way {st.failedBefore}, responses lost {st.lostAfter}, arrived twice {st.repeated}, error pages {st.errorPages}"
  IO.println s!"  requests stalled {st.stalled}; the tabs gave up {st.gaveUp} requests; {st.late} stalled requests were answered after their tab had given one up"
  IO.println s!"  {st.overtook} deliveries overtook an older one; with their switch off, tabs dropped {st.droppedOff} responses that still arrived and queued {st.clicksOff} clicks"
  IO.println s!"  {st.followed} requests followed a response at once. Of the responses with new entries, {st.forBoth} said the log goes on and left messages to send, {st.forMore} said the log goes on (nothing pending) and {st.forPending} left messages to send (the log ends): followed; {st.atEnd} said the log ends and left nothing to send: not followed"
  IO.println s!"  {st.known} responses carried only entries their tab already had, {st.knownMore} of them saying that the log goes on: not followed"
  IO.println s!"  the rogue id: {st.rogueRequests} requests of its own making, {st.rogueEntries} log entries"
  IO.println s!"  refused, with the room unchanged: {st.forged} under a tab's id without its secret, {st.otherEpoch} for another epoch, {st.garbage} that are not requests"
  IO.println s!"  the tabs counted {st.syncs} replies applied, {st.replays} replays over other tabs' entries, {st.errors} failed requests"
  IO.println s!"  sheets checked {st.views}; checkpoints {st.checkpoints} ({st.optimistic} screens compared with pending messages on top), {st.rounds} rounds of fair delivery in all, {st.longest} in the longest spell; failed checks {st.fails.count}"

/-! ### Any response at all -/

structure LieStats where
  msgs : Nat := 0
  /-- Responses that made a tab join, that it applied as a reply, that changed the sheet it
  shows, and that made it give the log up for lost. -/
  joins : Nat := 0
  applied : Nat := 0
  changed : Nat := 0
  lost : Nat := 0
  fails : Failures := {}

/-- A response no honest sequencer would send. -/
def lie (m : Tab) : SimM Response := do
  let status := #[0, 200, 200, 200, 200, 200, 404, 409, 500, 502][(← below 10)]!
  let epoch ← (do if (← chance 9 10) then pure m.epoch else pure (m.epoch + 1))
  let body ← match (← below 6) with
    | 0 => pure "<html>502 Bad Gateway</html>"
    | 1 => pure ""
    | 2 => do pure (Proto.encodeJoin { id := ← below 6, secret := ← below 100, epoch })
    | _ => do
      -- a well-formed reply, mostly for the tab's epoch and from where it is, so that it applies;
      -- its entries were never logged by anyone, and some are under the tab's own id
      let mut entries := []
      for _ in [0:(← below 6)] do
        entries := (← below 6, ← (do if (← chance 1 6) then pure junk[(← below junk.size)]! else genMsg)) :: entries
      let start ← if (← chance 3 4) then pure m.client.seen else below (m.client.seen + 3)
      pure (Proto.encodeReply { epoch, start, more := ← chance 1 2, entries })
  return { ok := status == 200, status, body }

/-- The real program fed arbitrary messages, from `init`. Only the sheet's rule is checked, and
that a tab that has joined keeps its id. -/
def lies (runs len : Nat) : SimM LieStats := do
  let mut st : LieStats := {}
  for _ in [0:runs] do
    let mut m := (Together.program.init "").1
    for _ in [0:len] do
      let kind ← below 10
      let msg : Together.Msg ←
        if kind < 3 then click
        else if kind == 3 then pure .tick
        else if kind == 4 then (do pure (.online (← chance 4 5)))
        else if kind == 5 then (do pure (.joined (← lie m)))
        else (do pure (.synced (← lie m)))
      let m' := (Together.program.update msg m).1
      st := { st with
        msgs := st.msgs + 1, joins := st.joins + b2n (m'.joined && !m.joined),
        applied := st.applied + (m'.syncs - m.syncs), lost := st.lost + b2n (m'.lost && !m.lost),
        changed := st.changed + b2n (m'.syncs > m.syncs && (Together.app.shown m').seats != (Together.app.shown m).seats),
        fails := (st.fails.check (okB (Together.app.shown m')) "a tab shows an invalid sheet after a lie").check
          (!m.joined || (m'.joined && m'.client.id == m.client.id)) "a response changed the id of a tab that had joined" }
      -- a tab that has given its log up drops every `sync` response from then on (a fixed
      -- scenario checks that): a new tab takes its place, so that the lies keep being applied
      m := if m'.lost then (Together.program.init "").1 else m'
  return st

end Prog

/-! ## Fixed scenarios -/

/-- How often `pat` occurs in `s`. -/
def occurrences (s pat : String) : Nat := (s.splitOn pat).length - 1

/-- The sheet's view renders buttons for this tab, and every one of them is disabled. -/
def allDisabled (m : Prog.Tab) : Bool :=
  let page := (Together.program.view m).render
  occurrences page "<button" > 0 && occurrences page "<button" == occurrences page " disabled=\"\""

/-- Characters a text format could trip over: its own separators and escapes, control characters,
digits, and characters of two, three and four bytes. -/
def alphabet : Array Char :=
  #['\n', ' ', '\\', 'n', 's', 'a', '0', '9', '\r', '\t', Char.ofNat 0, 'é', '語', '😀', Char.ofNat 0xFEFF, '_', '-']

def genText : SimM String := do
  let mut s := ""
  for _ in [0:(← below 9)] do
    s := s.push alphabet[(← below alphabet.size)]!
  return s

/-- Zero, small, large, or of more than 64 bits. -/
def genNat : SimM Nat := do
  match (← below 4) with
  | 0 => pure 0
  | 1 => below 10
  | 2 => below 1000000
  | _ => Prog.genSecret

/-- The text format on random content: whatever the texts and numbers, decoding the encoding
gives them back. Returns how many cases ran, and how many texts held a line break, a space, a
backslash, a character outside ASCII, or nothing. -/
def formatProperty (cases : Nat) : SimM (Except String (Nat × Nat × Nat × Nat × Nat × Nat)) := do
  let mut counts := (0, 0, 0, 0, 0)
  for _ in [0:cases] do
    let mut msgs := []
    for _ in [0:(← below 5)] do
      msgs := (← genText) :: msgs
    for t in msgs do
      let (a, b, c, d, e) := counts
      counts := (a + b2n (t.contains '\n'), b + b2n (t.contains ' '), c + b2n (t.contains '\\'),
                 d + b2n (t.toList.any (·.toNat > 127)), e + b2n t.isEmpty)
      let f := Proto.escape t
      if f.contains '\n' || f.contains ' ' then return .error s!"the field of {t.quote} holds a space or a line break: {f.quote}"
      if Proto.unescape f != t then return .error s!"{t.quote} is escaped to {f.quote}, which unescapes to {(Proto.unescape f).quote}"
    let q : Proto.Request := { epoch := ← genNat, id := ← genNat, secret := ← genNat, start := ← genNat, firstSeq := ← genNat, msgs }
    if Proto.decodeRequest (Proto.encodeRequest q) != some q then return .error s!"a request does not come back: {(Proto.encodeRequest q).quote}"
    if ((Proto.encodeRequest q).splitOn "\n").length != msgs.length + 1 then return .error s!"a request of {msgs.length} messages is not {msgs.length + 1} rows: {(Proto.encodeRequest q).quote}"
    let mut entries := []
    for m in msgs do
      entries := (← genNat, m) :: entries
    let r : Proto.Reply := { epoch := ← genNat, start := ← genNat, more := ← chance 1 2, entries }
    if Proto.decodeReply (Proto.encodeReply r) != some r then return .error s!"a reply does not come back: {(Proto.encodeReply r).quote}"
    let j : Proto.Join := { id := ← genNat, secret := ← genNat, epoch := ← genNat }
    if Proto.decodeJoin (Proto.encodeJoin j) != some j then return .error s!"a join reply does not come back: {(Proto.encodeJoin j).quote}"
    -- bodies nobody encoded: the decoders must answer, whatever they answer
    let garbage := " ".intercalate [← genText, toString (← genNat), ← genText]
    if (Proto.decodeRequest garbage).isSome && (Proto.decodeReply garbage).isSome && (Proto.decodeJoin garbage).isSome then
      return .error s!"{garbage.quote} is a request, a reply and a join reply at once"
  let (a, b, c, d, e) := counts
  return .ok (cases, a, b, c, d, e)

/-- The sheet's steps, its codec, and the text format of the round trips. -/
def formats (rng : Rng) : IO Unit := do
  -- a take, a take in a full shift, a take by a seated visitor, a leave, a leave by nobody
  let steps : List (Nat × Seats.Msg) := [(1, .take 1), (2, .take 1), (3, .take 1), (2, .take 0), (4, .take 0),
      (5, .take 0), (1, .leave), (9, .leave), (3, .take 1), (6, .take 4)]
  expectEq (Seats.machine.run Seats.machine.init steps).render "0: 4; 1: 2, 3; 2: ; 3: " "the sheet's steps"
  -- a shift that does not exist has no seat: whoever tried it holds none, and can take the Door
  expectEq (Seats.machine.run Seats.machine.init [(6, .take 4), (6, .take 0)]).seats [(0, 6)] "a take in a shift that does not exist does nothing"
  -- a clear empties the sheet, whether its sender holds a seat or not; the next take starts it again
  expectEq (Seats.machine.run Seats.machine.init (steps ++ [(7, .clear)])).render "0: ; 1: ; 2: ; 3: " "a clear empties the sheet"
  expectEq (Seats.machine.run Seats.machine.init (steps ++ [(4, .clear)])).render "0: ; 1: ; 2: ; 3: " "a clear takes its sender's seat too"
  expectEq (Seats.machine.run Seats.machine.init (steps ++ [(7, .clear), (4, .take 3)])).render "0: ; 1: ; 2: ; 3: 4" "a take after a clear"
  for m in [Seats.Msg.leave, .clear, .take 0, .take 3, .take 4, .take 999] do
    expect ((Seats.dec (Seats.enc m)).map Seats.enc == some (Seats.enc m)) s!"codec round trip of {Seats.enc m}"
  for s in junk do
    expect (Seats.dec s).isNone s!"{s.quote} decodes"
  expect ((Seats.dec "t 1000").isNone && (Seats.dec ("t " ++ "".pushn '9' 900)).isNone) "a shift number of more than three digits is not read"
  -- join
  expectEq (Proto.encodeJoin { id := 7, secret := 99, epoch := 123456789 }) "7 99 123456789" "a join reply"
  expect (Proto.decodeJoin "<html>").isNone "an error page is not a join reply"
  expect (Proto.decodeJoin "7 99").isNone "a join reply without its epoch is refused"
  expect (Proto.decodeJoin "7 99 5\n1 l").isNone "a join reply followed by another row is refused"
  expect (Proto.decodeJoin "7 99 5 1").isNone "a join reply with a fourth field is refused"
  -- a field no encoder wrote: a backslash before any other character stands for that character,
  -- and one at the very end is dropped
  expectEq (Proto.unescape "a\\xb\\") "axb" "an escape that `escape` does not write"
  -- a request carries the tab's position and its pending messages as ops numbered from `acked`
  let c : Client Seats.State String := { Client.new Seats.wire 3 with seen := 40, acked := 5, pending := ["t 0", "l", "", "a\nb", "\\n", "t 2"] }
  let body := Proto.encodeRequest (Proto.request 99 4242 c)
  expectEq body "99 3 4242 40 5\nt\\s0\nl\n\na\\nb\n\\\\n\nt\\s2" "a request"
  match Proto.decodeRequest body with
  | none => throw (IO.userError "FAILED: a request does not decode")
  | some q =>
    expectEq (q.epoch, q.id, q.secret, q.start, q.firstSeq) (99, 3, 4242, 40, 5) "request head"
    expect (q.ops == c.outbox) "a request carries the outbox"
  let idle : Client Seats.State String := { Client.new Seats.wire 3 with seen := 40, acked := 5 }
  expectEq ((Proto.decodeRequest (Proto.encodeRequest (Proto.request 99 1 idle))).map (·.msgs)) (some []) "a request with nothing pending"
  expectEq ((Proto.decodeRequest (Proto.encodeRequest (Proto.request 99 1 { idle with pending := [""] }))).map (·.msgs)) (some [""])
    "a request with one empty message is not a request with none"
  -- a long pending queue goes out as a prefix: at most `maxMsgs` messages and `maxMsgBytes` bytes
  let big : Client Seats.State String := { Client.new Seats.wire 3 with pending := List.replicate 20000 "t 1" }
  let q := Proto.request 1 1 big
  expect (q.msgs.length == Proto.maxMsgs && q.ops == big.outbox.take q.msgs.length) s!"a long queue goes out as its first {Proto.maxMsgs} messages ({q.msgs.length})"
  let wide : Client Seats.State String := { Client.new Seats.wire 3 with pending := List.replicate 50 ("".pushn 'x' 300) }
  expectEq (Proto.request 1 1 wide).msgs.length 3 "long messages: as many as fit in the byte budget"
  -- the budget is in bytes, not in characters
  expectEq (Proto.request 1 1 { wide with pending := List.replicate 10 ("".pushn 'é' 300) }).msgs.length 1
    "messages of 300 two-byte characters: one fits in the byte budget"
  -- a prefix, never a selection: the request stops at the first message that does not fit
  let x600 := "".pushn 'x' 600
  expect ((Proto.request 1 1 { wide with pending := [x600, x600, "l"] }).msgs == [x600]) "messages of 600, 600 and 1 bytes go out as the first one"
  -- the largest requests a tab builds fit the default limits of a room: the most rows with every
  -- byte doubled by escaping, and the most bytes for the fewest characters
  let lim : Limits := {}
  for (what, msg) in [("line breaks", "\n\n\n\n\n"), ("four-byte characters", "".pushn '😀' 5)] do
    let worst : Client Seats.State String :=
      { Client.new Seats.wire 1000 with seen := 10000, acked := 10000, pending := List.replicate 300 msg }
    let q := Proto.request (2 ^ 64 - 1) (2 ^ 128 - 1) worst
    let body := Proto.encodeRequest q
    expect (body.utf8ByteSize ≤ lim.maxBytes && q.msgs.length ≤ lim.maxMsgs && Proto.bytes q.msgs ≤ lim.maxMsgBytes)
      s!"the largest request of {what} a tab builds ({body.utf8ByteSize} bytes, {q.msgs.length} messages of {Proto.bytes q.msgs} bytes) fits the default limits"
  -- a reply
  let entries : List (Nat × String) := [(1, "t 0"), (2, ""), (1, "a b  c"), (3, "l\nl"), (4, "\\")]
  expectEq (Proto.encodeReply { epoch := 5, start := 17, more := false, entries }) "5 17 0\n1 t\\s0\n2 \n1 a\\sb\\s\\sc\n3 l\\nl\n4 \\\\" "a reply"
  expectEq (Proto.encodeReply { epoch := 5, start := 17, more := true, entries := [(9, "l")] }) "5 17 1\n9 l" "a reply that says the log goes on"
  for more in [false, true] do
    expect (Proto.decodeReply (Proto.encodeReply { epoch := 5, start := 17, more, entries }) == some { epoch := 5, start := 17, more, entries }) "reply round trip"
  expect (Proto.decodeReply "5 17 0" == some { epoch := 5, start := 17, more := false, entries := [] }) "a reply with no entries"
  expect (Proto.decodeReply "5 17 1\n9 l" == some { epoch := 5, start := 17, more := true, entries := [(9, "l")] }) "a reply that says the log goes on is read so"
  expect (Proto.decodeReply "5 17 0\n1 t\\s0\nx l").isNone "a reply with a malformed row is refused whole"
  expect (Proto.decodeReply "5 17 0\n1 t 0").isNone "a reply whose message holds a bare space is refused"
  expect (Proto.decodeReply "<html>502 Bad Gateway</html>").isNone "an error page is not a reply"
  expect ((Proto.decodeReply "5 x 0\n1 l").isNone && (Proto.decodeReply "x 5 0").isNone) "a reply whose epoch or start is not a number is refused"
  -- the first row ends with `1` or `0`, and no other text stands for either; without that field,
  -- or with one field more, the body is not a reply
  for body in ["5 17", "5 17\n9 l", "5 17 ", "5 17 2", "5 17 01", "5 17 10", "5 17 true", "5 17 1 1", "5 17 x\n9 l"] do
    expect (Proto.decodeReply body).isNone s!"{body.quote} is refused: its first row is not an epoch, a start, and 1 or 0"
  -- of every field of one or two characters of `alphabet` (escaped, as an encoder writes a
  -- field), only `0` and `1` are read as `more`
  for a in alphabet do
    for f in [Proto.escape (String.singleton a)] ++ alphabet.toList.map (fun b => Proto.escape (String.ofList [a, b])) do
      expect ((Proto.decodeReply s!"5 17 {f}").isSome == (f == "0" || f == "1")) s!"only 0 and 1 are read as `more`: the field {f.quote}"
  -- a long reply is decoded and received in one piece (no recursion as deep as the reply is long)
  let long : List (Nat × String) := (List.range 20000).map fun k => (k % 7 + 1, if k % 3 == 0 then "l" else s!"t {k % 5}")
  match Proto.decodeReply (Proto.encodeReply { epoch := 5, start := 0, more := false, entries := long }) with
  | none => throw (IO.userError "FAILED: a long reply does not decode")
  | some r =>
    let c := (Client.new Seats.wire 3).receive Seats.wire r.start r.entries
    expect (c.seen == 20000 && c.acked == (long.filter (·.1 == 3)).length && (c.view Seats.wire).seats == (replay long).seats) "a long reply is received whole"
  -- random content
  match (formatProperty 4000).run' rng with
  | .error e => throw (IO.userError s!"FAILED: {e}")
  | .ok (cases, breaks, spaces, backslashes, nonAscii, empty) =>
    expect (breaks > 0 && spaces > 0 && backslashes > 0 && nonAscii > 0 && empty > 0) "the random texts cover every kind"
    IO.println s!"sheet and formats: ok ({cases} random requests, replies and join replies come back; of their texts {breaks} held a line break, {spaces} a space, {backslashes} a backslash, {nonAscii} a character outside ASCII, {empty} were empty)"

/-- The pure functions of the room against requests nobody should make, and at each limit. -/
def room : IO Unit := do
  let lim : Limits := { maxReply := 8 }
  let enc (id secret start firstSeq : Nat) (msgs : List String) (epoch : Nat := 77) : String :=
    Proto.encodeRequest { epoch, id, secret, start, firstSeq, msgs }
  -- two tabs join
  let (r, a) := ({ epoch := 77 } : Room).join lim 1111
  expect (a == .joined { id := 1, secret := 1111, epoch := 77 }) "the first tab gets id 1 and its secret"
  let (r, a) := r.join lim 2222
  expect (a == .joined { id := 2, secret := 2222, epoch := 77 }) "the second tab gets id 2"
  -- an honest request: its ops go into the log under its id, and it gets the log from where it is
  let (r, a) := r.sync lim (enc 1 1111 0 0 ["t 1", "a\nb"])
  expect (a == .entries { epoch := 77, start := 0, more := false, entries := [(1, "t 1"), (1, "a\nb")] }) "an honest request is answered with the log"
  -- what must be refused, and must leave the room as it is
  let refusals : List (String × String × Answer) := [
    ("an id nobody was given", enc 3 1111 0 0 ["l"], .refused),
    ("id 0", enc 0 0 0 0 ["l"], .refused),
    ("id 0 with the first tab's secret", enc 0 1111 0 0 ["l"], .refused),
    ("the id after the last, with the last tab's secret", enc 3 2222 0 0 ["l"], .refused),
    ("a huge id", enc (10 ^ 40) 1111 0 0 ["l"], .refused),
    ("another tab's id with one's own secret", enc 1 2222 2 2 ["l"], .refused),
    ("the right id with a wrong secret", enc 1 1112 2 2 ["l"], .refused),
    ("the right id with no secret", enc 1 0 2 2 ["l"], .refused),
    ("the right id and secret for an old epoch", enc 1 1111 2 2 ["l"] 76, .gone),
    ("the right id and secret for a huge epoch", enc 1 1111 2 2 ["l"] (10 ^ 300), .gone),
    ("an empty body", "", .malformed),
    ("an error page", "<html>502 Bad Gateway</html>", .malformed),
    ("four numbers", "77 1 1111 2", .malformed),
    ("six numbers", "77 1 1111 2 2 9", .malformed),
    ("a negative number", "77 1 1111 -2 2", .malformed),
    ("a word for a number", "77 1 1111 two 2", .malformed),
    ("two spaces in the first row", "77 1 1111  2 2", .malformed),
    ("a message row with a bare space", "77 1 1111 2 2\nt 0", .malformed),
    ("a body over the limit", enc 1 1111 2 2 ["".pushn 'x' 5000], .tooLarge),
    ("a huge number over the limit", enc 1 1111 (10 ^ 5000) 2 [], .tooLarge),
    ("more messages than the limit", enc 1 1111 2 2 (List.replicate (Proto.maxMsgs + 1) "l"), .tooLarge),
    -- the gate looks at the sizes first: before whether the body is a request, and before the epoch
    ("a body over the limit that is not a request", "".pushn 'x' 5000, .tooLarge),
    ("more messages than the limit, for an old epoch", enc 1 1111 2 2 (List.replicate (Proto.maxMsgs + 1) "l") 76, .tooLarge)]
  for (what, body, want) in refusals do
    let (r', a) := r.sync lim body
    expect (a == want) s!"{what}: the wrong answer"
    expect (sameRoom r' r) s!"{what}: the room changed"
  -- huge numbers that fit in a body: a tab far ahead gets nothing, ops from the far future are ignored
  let (r', a) := r.sync lim (enc 1 1111 (10 ^ 300) 2 [])
  expect (a == .entries { epoch := 77, start := 10 ^ 300, more := false, entries := [] } && sameRoom r' r) "a tab far ahead of the log gets nothing"
  let (r', a) := r.sync lim (enc 1 1111 2 (10 ^ 300) ["l", "l"])
  expect (a == .entries { epoch := 77, start := 2, more := false, entries := [] } && sameRoom r' r) "ops numbered from the far future are ignored"
  -- replayed: the same request again appends nothing and gets the same answer
  let again := enc 2 2222 0 0 ["t 0", "l"]
  let (r, a1) := r.sync lim again
  let (r', a2) := r.sync lim again
  expect (a1 == a2 && sameRoom r' r && r.seq.log.size == 4) "a request that arrives twice is in the log once"
  -- reordered: a later request of a tab arrives before an earlier one
  let (r, _) := r.sync lim (enc 1 1111 4 2 ["t 2", "l", "t 3"])
  let (r, _) := r.sync lim (enc 1 1111 4 2 ["t 2"])
  expectEq ((r.seq.log.toList.filter (·.1 == 1)).map (·.2)) ["t 1", "a\nb", "t 2", "l", "t 3"] "requests that arrive out of order: each message once, in order"
  -- a tab writes under its own id only
  let before := r.seq.log.toList.filter (·.1 == 1)
  let (r, _) := r.sync lim (enc 2 2222 0 2 ["t 1", "t 2", "l"])
  expect (r.seq.log.toList.filter (·.1 == 1) == before && r.seq.log.size == 10) "a tab's request changes no other tab's entries"
  -- a tab far behind: at most `maxReply` entries per reply, and only the reply that was cut says
  -- that the log goes on
  let mut seen := 0
  let mut trips := 0
  let mut more := []
  for _ in [0:10] do
    let (_, a) := r.sync lim (enc 1 1111 seen 5 [])
    match a with
    | .entries rep =>
      expect (rep.entries.length ≤ lim.maxReply && rep.entries == (r.seq.log.toList.drop seen).take lim.maxReply) "a reply is a slice of the log"
      if !rep.entries.isEmpty then trips := trips + 1
      seen := seen + rep.entries.length
      more := more ++ [rep.more]
    | _ => throw (IO.userError "FAILED: a reply is not entries")
  expectEq (seen, trips, more) (10, 2, true :: List.replicate 9 false)
    "a tab that is behind catches up over several replies: the first says that the log goes on, the others that it ends"
  -- what a reply says about the rest of the log, at the boundaries: the log has 10 entries, a
  -- reply carries 8 at most, and a request's own messages are in the log before the reply is made
  let says (start : Nat) (msgs : List String) (firstSeq : Nat := 5) : Option (Nat × Bool) := match (r.sync lim (enc 1 1111 start firstSeq msgs)).2 with
    | .entries rep => some (rep.entries.length, rep.more)
    | _ => none
  for (what, start, msgs, want) in [
      ("a reply that ends exactly where the log ends does not say that the log goes on", 2, [], (8, false)),
      ("a reply with one entry beyond it says that the log goes on", 1, [], (8, true)),
      ("a reply of fewer entries than fit ends the log", 3, [], (7, false)),
      ("a tab that has the whole log is told that it ends", 10, [], (0, false)),
      ("so is a tab that says it is ahead of the log", 11, [], (0, false)),
      ("a request whose own message pushes the log one entry beyond its reply is told that the log goes on", 2, ["l"], (8, true)),
      ("a request whose own message is the last entry of its reply is told that the log ends", 3, ["l"], (8, false))] do
    expectEq (says start msgs) (some want) what
  -- a message that is sent again is in the log already and adds nothing: its reply, which ends where
  -- the log ends, is not told that the log goes on because of it
  expectEq (says 2 ["t 3"] 4) (some (8, false)) "the reply to a request whose message was already in the log is told that the log ends"
  -- the limit of ids: the next join starts the room over
  let lim3 : Limits := { maxIds := 2 }
  let (r2, a) := r.join lim3 3333
  expect (a == .joined { id := 1, secret := 3333, epoch := 78 }) "after the last id, a join starts the room over under the next epoch"
  expect (r2.seq.log.isEmpty && r2.secrets.size == 1) "the new room is empty"
  let (r2', a) := r2.sync lim3 (enc 1 1111 10 5 ["l"])
  expect (a == .gone && sameRoom r2' r2) "a tab of the old epoch is told so and changes nothing"
  let (r2, a) := r2.sync lim3 (enc 1 3333 0 0 ["t 0"] 78)
  expect (a == .entries { epoch := 78, start := 0, more := false, entries := [(1, "t 0")] } && r2.seq.log.size == 1) "the new room works"
  -- the limit of the log: a request that would overflow it starts the room over
  let lim4 : Limits := { maxLog := 12 }
  let (r3, a) := r.sync lim4 (enc 2 2222 10 5 ["l", "l"])
  expect (a matches .entries _ && r3.seq.log.size == 12) "a request that fills the log to its limit is taken"
  let (r4, a) := r3.sync lim4 (enc 2 2222 12 5 ["l", "l"])
  expect (a matches .entries _ && r4.seq.log.size == 12) "sent again, it adds nothing and is answered"
  let (r4, a) := r3.sync lim4 (enc 1 1111 12 5 ["l"])
  expect (a == .gone && r4.epoch == 78 && r4.seq.log.isEmpty && r4.secrets.isEmpty) "one more entry: the room starts over, and the request is told its epoch is gone"
  -- the limit of a body is in bytes, not in characters, and a body of exactly that size is taken
  let (g, _) := ({ epoch := 77 } : Room).join lim 1111
  let body := enc 1 1111 0 0 ["".pushn 'é' 60]
  let (g', a) := g.sync { maxBytes := body.length + 20 } body
  expect (body.length + 20 < body.utf8ByteSize && a == .tooLarge && sameRoom g' g)
    s!"a body of {body.length} characters and {body.utf8ByteSize} bytes is refused under a limit of {body.length + 20} bytes"
  expect ((g.sync { maxBytes := body.utf8ByteSize } body).2 matches .entries _) "a body of exactly maxBytes bytes is taken"
  expect ((g.sync { maxBytes := body.utf8ByteSize - 1 } body).2 == .tooLarge) "and refused under a limit of one byte less"
  -- so is the limit of a request's messages together: 1,000 bytes by default
  let x (n : Nat) := "".pushn 'x' n
  for (what, msgs, taken) in [("one message of 1,000 bytes", [x 1000], true), ("one of 1,001 bytes", [x 1001], false),
      ("messages of 600 and 400 bytes", [x 600, x 400], true), ("messages of 600 and 401 bytes", [x 600, x 401], false),
      ("500 two-byte characters", ["".pushn 'é' 500], true), ("501 two-byte characters", ["".pushn 'é' 501], false)] do
    let (g', a) := g.sync {} (enc 1 1111 0 0 msgs)
    let ok := match a with
      | .entries rep => taken && rep.entries == msgs.map fun m => (1, m)
      | .tooLarge => !taken && sameRoom g' g
      | _ => false
    expect ok s!"{what}: the wrong answer, or the room changed"
  -- the defaults, as docs/SYNC.md states them
  let d : Limits := {}
  expectEq (d.maxBytes, d.maxMsgs, d.maxMsgBytes, d.maxReply, d.maxIds, d.maxLog) (2400, 200, 1000, 500, 1000, 10000)
    "the default limits of a room are the documented ones"
  -- the whole secret is compared, however long it is
  let big := 2 ^ 100 + 12345
  let (s, _) := ({ epoch := 77 } : Room).join lim big
  for wrong in [big + 2 ^ 64, big % 2 ^ 64, big + 2 ^ 128] do
    let (s', a) := s.sync lim (enc 1 wrong 0 0 ["l"])
    expect (a == .refused && sameRoom s' s) s!"a secret that agrees with the right one in its low bits only ({wrong}) is refused"
  IO.println "room: ok (hostile requests refused with the room unchanged; replayed, reordered, far ahead, far behind; the limits; what a reply says about the rest of the log)"

open Prog in
/-- A forged request under another tab's id. Before requests carried a secret, one such request
made that tab's pending change vanish. Now it is refused, and the victim's change reaches the
log. -/
def forged : IO Unit := do
  let lim : Limits := {}
  let (r, v) ← open_ Together.app lim { epoch := 856099317 }
  expectEq v.status.id (some 1) "the victim joins as Visitor 1"
  -- offline, she takes the Door
  let (r, v, _) ← tell Together.app lim r v (.online false)
  let (r, v, _) ← tell Together.app lim r v (.ui (.take 0))
  expectEq ((Together.app.shown v).render, v.status.pending, r.seq.log.size) ("0: 1; 1: ; 2: ; 3: ", 1, 0) "offline, her click is pending"
  -- a request under her id that takes a seat, with every secret but hers
  for guess in [0, 1, v.secret + 1, v.secret - 1, 856099317] do
    let body := Proto.encodeRequest { epoch := r.epoch, id := 1, secret := guess, start := 0, firstSeq := 0, msgs := ["t 3"] }
    let (r', a) := r.sync lim body
    expect (a == .refused && sameRoom r' r) s!"a request under her id with the secret {guess} is refused"
  -- the forger joins, tries its own secret under her id, and can only act as itself
  let (r, a) := r.join lim 424242
  expect (a == .joined { id := 2, secret := 424242, epoch := r.epoch }) "the forger joins"
  let (r', a) := r.sync lim (Proto.encodeRequest { epoch := r.epoch, id := 1, secret := 424242, start := 0, firstSeq := 0, msgs := ["t 3"] })
  expect (a == .refused && sameRoom r' r) "its own secret does not open her id"
  let (r, a) := r.sync lim (Proto.encodeRequest { epoch := r.epoch, id := 2, secret := 424242, start := 0, firstSeq := 0, msgs := ["t 3"] })
  expect (a == .entries { epoch := r.epoch, start := 0, more := false, entries := [(2, "t 3")] }) "under its own id it takes a seat for itself"
  -- back online: her click reaches the log and is confirmed
  let (r, v, _) ← tell Together.app lim r v (.online true)
  expectEq r.seq.log.toList [(2, "t 3"), (1, "t 0")] "her click is in the log, under her id"
  expectEq ((Together.app.shown v).render, v.status.pending, v.status.errors) ("0: 1; 1: ; 2: ; 3: 2", 0, 0) "and on her screen, confirmed"
  IO.println "forged request: ok (refused without her secret; her pending click reached the log)"

open Prog in
/-- A long pending queue. The core and the format: a client with 1,100 pending messages catches
up over several round trips, each carrying a prefix of the queue. The real program: offline for
1,100 clicks it keeps `maxPending` of them, says that its queue is full, and catches up. -/
def longOffline : IO Unit := do
  let lim : Limits := {}
  -- the core, which has no bound of its own
  let (r, _) := ({ epoch := 5 } : Room).join lim 111
  let (r, _) := r.join lim 222
  let texts := (List.range 1100).map fun k => if k % 2 == 0 then s!"t {k / 2 % 4}" else "l"
  let mut c := texts.foldl Client.act (Client.new Seats.wire 1)
  -- meanwhile the other tab acts, so that this one is behind as well
  let (r, _) := r.sync lim (Proto.encodeRequest { epoch := 5, id := 2, secret := 222, start := 0, firstSeq := 0, msgs := ["t 3"] })
  let mut room := r
  let mut trips := 0
  while !c.pending.isEmpty && trips < 50 do
    let body := Proto.encodeRequest (Proto.request 5 111 c)
    expect (body.utf8ByteSize ≤ lim.maxBytes) "a request of a long queue is within the room's limit"
    let (r, a) := room.sync lim body
    room := r
    match a with
    | .entries rep => c := c.receive Seats.wire rep.start rep.entries
    | _ => throw (IO.userError "FAILED: a request of a long queue is not answered with entries")
    trips := trips + 1
  expect (c.pending.isEmpty && trips ≥ 6) s!"1,100 pending messages take several round trips ({trips})"
  expect ((room.seq.log.toList.filter (·.1 == 1)).map (·.2) == texts) "the log holds the 1,100 messages, once and in order"
  expect (c.seen == 1101 && (c.view Seats.wire).seats == (replay room.seq.log.toList).seats) "and the client shows the replay of the log"
  -- the real program: its queue is bounded
  let (r, m) ← open_ Together.app lim { epoch := 5 }
  let (r, other) ← open_ Together.app lim r
  let (r, m, _) ← tell Together.app lim r m (.online false)
  let (r, m) ← (List.range 1100).foldlM (init := (r, m)) fun (r, m) k => do
    let (r, m, _) ← tell Together.app lim r m (.ui (if k % 2 == 0 then .take (k / 2 % 4) else .leave))
    return (r, m)
  expectEq (m.status.pending, m.status.full, r.seq.log.size) (Sync.maxPending, true, 0) "offline for 1,100 clicks, the tab keeps maxPending of them and says that its queue is full"
  expect (allDisabled m && occurrences (Together.program.view m).render "id=\"full\"" == 1) "the sheet's view says so too, and disables every button"
  expect (m.client.pending == texts.take Sync.maxPending) "the first ones, in order"
  let (r, other, _) ← tell Together.app lim r other (.ui (.take 3))
  let (r, m, urls) ← tell Together.app lim r m (.online true)
  let syncs := (urls.filter (· == "sync")).size
  expectEq urls.toList ["sync", "sync", "sync"]
    "back online, three requests in a row carry the queue (200 messages at most each), and none follows the reply that confirms the last of it"
  expectEq (m.status.pending, m.status.full, m.status.errors, m.client.seen) (0, false, 0, Sync.maxPending + 1) "every queued click is confirmed, and no request failed"
  expect ((r.seq.log.toList.filter (·.1 == 1)).map (·.2) == texts.take Sync.maxPending) "the log holds the queued messages, once and in order"
  expect ((Together.app.shown m).seats == (replay r.seq.log.toList).seats) "it shows the replay of the log"
  -- the other tab has one entry and the log 501: its reply carries the 500 that fit, and ends
  -- exactly where the log ends
  let (r, other, urls) ← tell Together.app lim r other .tick
  expect ((Together.app.shown other).seats == (replay r.seq.log.toList).seats && other.client.seen == Sync.maxPending + 1) "and so does the other tab"
  expectEq urls.toList ["sync"] "in one request: its reply of 500 entries ends where the log ends, and is followed by none"
  -- with room in the queue again, a click is taken
  let (r, m, _) ← tell Together.app lim r m (.ui .clear)
  expect (r.seq.log.toList.getLast? == some (1, "c") && m.status.pending == 0 && (Together.app.shown m).seats.isEmpty) "with room in the queue again, a click is taken"
  IO.println s!"long offline: ok (1,100 pending messages reached the log in {trips} requests; the program kept {Sync.maxPending} of 1,100 clicks and sent them in {syncs} requests in a row)"

/-- A second shared app, whose messages are arbitrary text: a board of (sender, text) lines. -/
def board : Shared (List (Nat × String)) String Unit String :=
  { machine := { init := [], step := fun who text s => s ++ [(who, text)] }, codec := { enc := id, dec := some },
    initLocal := fun _ => (), update := fun text _ _ => ((), [text]), view := fun _ _ _ => .text "" }

open Prog in
/-- Any message text survives the program, the format and the room; a text too long for any
request is not queued. -/
def anyText : IO Unit := do
  let lim : Limits := {}
  let (r, a) ← open_ board lim { epoch := 9 }
  let (r, b) ← open_ board lim r
  let texts := ["a\nb", "", " ", "\\", "\\n", "\\s", "x y\\", "line one\r\nline two\n", "\t", "é語😀", (Char.ofNat 0).toString,
                (Char.ofNat 0xFEFF).toString ++ "bom", "1 2 3", "l", "".pushn '\n' Proto.maxMsgBytes]
  let (r, a) ← texts.foldlM (init := (r, a)) fun (r, a) t => do
    let (r, a, _) ← tell board lim r a (.ui t)
    return (r, a)
  let want := texts.map fun t => (1, t)
  expect (r.seq.log.toList == want) "every text is one log entry, as it was typed"
  let (_, b, _) ← tell board lim r b .tick
  expect (board.shown b == want && board.shown a == want) "and both tabs replay it"
  -- too long for any request: not queued, and the tab is not stuck
  let (r, a, _) ← tell board lim r a (.ui ("".pushn 'x' (Proto.maxMsgBytes + 1)))
  expect (a.status.pending == 0 && r.seq.log.size == texts.length) "a message over the limit is not queued"
  -- the limit is in bytes: 501 two-byte characters are over it
  let (r, a, urls) ← tell board lim r a (.ui ("".pushn 'é' (Proto.maxMsgBytes / 2 + 1)))
  expect (a.status.pending == 0 && r.seq.log.size == texts.length && urls.isEmpty) "nor is one that is over the limit in bytes and under it in characters"
  let (r, a, _) ← tell board lim r a (.ui "after")
  expect (a.status.pending == 0 && r.seq.log.toList.getLast? == some (1, "after")) "and the next message goes through"
  IO.println s!"any text: ok ({texts.length} texts with line breaks, spaces, backslashes, control characters and none at all, each one log entry)"

/-- A third shared app, with what the other two do not have: local state that starts from the
flags, an update that reads the shared state and sends two shared messages (none for the empty
text, which stays in the tab), and a view that shows what it is handed. -/
def twice : Shared (List (Nat × String)) String (String × Nat) String :=
  { machine := { init := [], step := fun who text s => s ++ [(who, text)] }, codec := { enc := id, dec := some },
    initLocal := fun flags => (flags, 0),
    update := fun text (flags, n) s =>
      ((flags, n + 1), if text.isEmpty then [] else [s!"{text}{s.length}", s!"{text}{s.length}!"]),
    view := fun (flags, n) s st => .text s!"{flags} {n} {s.length} {st.pending}" }

open Prog in
/-- What the wrapper owes an app, beyond what Together and `board` use. -/
def contract : IO Unit := do
  let lim : Limits := {}
  let (r, m) ← open_ twice lim { epoch := 3 } "hello"
  expectEq m.loc ("hello", 0) "initLocal is handed the page's flags"
  let (r, m, _) ← tell twice lim r m (.online false)
  let (r, m, _) ← tell twice lim r m (.ui "a")
  expectEq m.client.pending ["a0", "a0!"] "a UI message that sends two shared messages queues both, in order"
  expectEq m.loc ("hello", 1) "the local state update returns is kept"
  expectEq (twice.program.view m).render "hello 1 2 2" "the view is handed the local state, the shared state with the pending messages on top, and the status"
  let (r, m, _) ← tell twice lim r m (.ui "b")
  expectEq m.client.pending ["a0", "a0!", "b2", "b2!"] "update is handed the shared state the tab shows, pending messages included"
  let (r, m, _) ← tell twice lim r m (.online true)
  expectEq r.seq.log.toList [(1, "a0"), (1, "a0!"), (1, "b2"), (1, "b2!")] "the log holds them in that order"
  -- a UI message that stays in the tab changes the local state and starts no request: a tab would
  -- otherwise ask at every keystroke
  let (r, m, urls) ← tell twice lim r m (.ui "")
  expect (urls.isEmpty && m.loc == ("hello", 3) && m.status.pending == 0) s!"a UI message that stays in the tab starts no request ({urls})"
  let (r, m, urls) ← tell twice lim r m (.ui "c")
  expect (urls.toList == ["sync"] && r.seq.log.size == 6 && m.status.pending == 0)
    s!"one that sends shared messages starts one request for them, and the reply that confirms them is followed by none ({urls})"
  -- at the bound of the queue the messages of one event are taken one by one: here the first of two
  let (r, m, _) ← tell twice lim r m (.online false)
  let m := { m with client := (List.replicate (Sync.maxPending - 1) "x").foldl Client.act m.client }
  let (_, m, _) ← tell twice lim r m (.ui "d")
  expect (m.status.pending == Sync.maxPending && m.status.full && m.client.pending.getLast? == some s!"d{6 + Sync.maxPending - 1}")
    s!"with room for one more, the first of an event's two messages is queued and the second is not ({m.client.pending.getLast?})"
  -- a message that is too long for any request is left out alone, and takes no room in the queue:
  -- with room for one, the message after it is queued
  let longFirst := { board with update := fun text _ _ => ((), ["".pushn 'x' (Proto.maxMsgBytes + 1), text]) }
  let (lr, lm) ← open_ longFirst lim { epoch := 4 }
  let (lr, lm, _) ← tell longFirst lim lr lm (.online false)
  let lm := { lm with client := (List.replicate (Sync.maxPending - 1) "x").foldl Client.act lm.client }
  let (_, lm, _) ← tell longFirst lim lr lm (.ui "d")
  expect (lm.status.pending == Sync.maxPending && lm.client.pending.getLast? == some "d")
    "with room for one more, a message that is too long is left out and the one after it is queued"
  IO.println "contract: ok (flags, local state, two shared messages from one event, an update that reads the shared state, a message that stays in the tab, the bound in the middle of an event)"

/-- Is the timer on? -/
def ticking (m : Prog.Tab) : Bool := match Together.program.subscriptions m with
  | .every .. => true
  | _ => false

/-- The URLs of the requests a command starts. -/
def asks (cmd : Cmd Together.Msg) : List String := ((Prog.fetches 0 cmd #[]).map (·.url)).toList

/-- `n` ticks of the timer with nothing in between: the tab afterwards, and the URLs it asked. -/
def ticks (n : Nat) (m : Prog.Tab) : Prog.Tab × List String := Id.run do
  let mut m := m
  let mut urls := []
  for _ in [0:n] do
    let (m', cmd) := Together.program.update .tick m
    m := m'
    urls := urls ++ asks cmd
  return (m, urls)

/-- `n` ticks of a tab whose every request is answered at once, each with `r`: how many requests
each tick led to, the ones that followed an answer included (cut off at 50). -/
def repeating (r : Response) (n : Nat) (m : Prog.Tab) : List Nat := Id.run do
  let mut m := m
  let mut counts := []
  for _ in [0:n] do
    let (m', cmd) := Together.program.update .tick m
    m := m'
    let mut asked := (asks cmd).length
    let mut waiting := asked
    for _ in [0:50] do
      if waiting == 0 then break
      let (m', cmd) := Together.program.update (.synced r) m
      m := m'
      waiting := waiting - 1 + (asks cmd).length
      asked := asked + (asks cmd).length
    counts := counts ++ [asked]
  return counts

/-- A tab that only listens while another tab writes. At each of `n` ticks the writer first
appends `burst` entries; then the tab ticks, and every request it issues reaches the room after
the writer has appended `perTrip` more, and is answered at once. Returns how many requests the
tab issued at each tick (cut off at 50), the tab, and the room. -/
def listening (lim : Limits) (room : Room) (writer : Proto.Join) (burst perTrip n : Nat) (m : Prog.Tab) :
    List Nat × Prog.Tab × Room := Id.run do
  let write (room : Room) (k : Nat) : Room := (List.range k).foldl (fun room _ =>
    (room.sync lim (Proto.encodeRequest { epoch := writer.epoch, id := writer.id, secret := writer.secret, start := room.seq.log.size,
                                          firstSeq := room.seq.next.getD writer.id 0, msgs := ["l"] })).1) room
  let mut room := room
  let mut m := m
  let mut counts := []
  for _ in [0:n] do
    room := write room burst
    let (m', cmd) := Together.program.update .tick m
    m := m'
    let mut queue := Prog.fetches 0 cmd #[]
    let mut asked := 0
    for _ in [0:50] do
      let some r := queue[asked]? | break
      room := write room perTrip
      let (room', resp) := Prog.route lim room r.url r.body 0
      let (m', cmd) := Together.program.update (r.k resp) m
      room := room'
      m := m'
      queue := Prog.fetches 0 cmd queue
      asked := asked + 1
    counts := counts ++ [asked]
  return (counts, m, room)

open Prog in
/-- Two tabs through the real program and the room, by hand. -/
def scenarios : IO Unit := do
  let lim : Limits := {}
  let (w, st) := World.new lim 77 2 {}
  -- nothing shared can be done before the tab has an id
  let (w, st) := feed w st 0 (.ui (.take 0))
  expect (w.tabs[0]!.client.pending.isEmpty && w.tabs[0]!.status.id.isNone) "a click before join is dropped"
  -- a failed request is not a join reply, whatever its body; the next tick asks again
  let (m', cmd) := Together.program.update (.joined (failure 500 "3 5 77")) w.tabs[0]!
  expect (!m'.joined && m'.errors == 1 && !m'.busy && (asks cmd).isEmpty) "a failed join request does not join"
  expectEq (ticks 1 m').2 ["join"] "the next tick asks to join again"
  let (w, st, settled) := settle w st
  expect settled "two tabs join"
  expectEq (w.tabs.map (·.status.id)).toList [some 1, some 2] "ids from the room"
  expect (w.tabs[0]!.secret != w.tabs[1]!.secret && w.tabs.all (·.epoch == 77)) "each tab has its secret and the epoch"
  -- a second join reply does not change a tab's id or secret
  let (m', _) := Together.program.update (.joined (ok "9 9 77")) w.tabs[0]!
  expect (m'.status.id == some 1 && m'.secret == w.tabs[0]!.secret) "a tab joins once"
  -- double booking: both offline, both take the one Door seat, both back online
  let (w, st) := feed w st 0 (.online false)
  let (w, st) := feed w st 1 (.online false)
  let asked := w.toServer.size
  let (w, st) := feed w st 1 (.ui (.take 0))
  let (w, st) := feed w st 0 (.ui (.take 0))
  let (w, st) := feed w st 0 .tick
  expectEq (w.tabs.map fun m => (Together.app.shown m).render).toList ["0: 1; 1: ; 2: ; 3: ", "0: 2; 1: ; 2: ; 3: "]
    "offline, each tab shows its own click at once"
  expect (w.toServer.size == asked && w.tabs.all (·.status.pending == 1)) "offline tabs send nothing"
  let (w, st, settled) := settle w st
  expect settled "the two tabs catch up"
  let sheet := (replay w.srv.room.seq.log.toList).render
  expectEq w.srv.room.seq.log.size 2 "both takes are in the log"
  expect (sheet == "0: 1; 1: ; 2: ; 3: " || sheet == "0: 2; 1: ; 2: ; 3: ") s!"one visitor holds the Door seat ({sheet})"
  expectEq (w.tabs.map fun m => (Together.app.shown m).render).toList [sheet, sheet]
    "caught up with nothing pending, both tabs show the replay of the log"
  expectEq (w.tabs.map (·.status.replays)).toList.sum 1 "the tab whose take came second counts one replay over the other's entry"
  -- every reply on the way said that the log ends, and left its tab nothing to send: none was
  -- followed by a request
  let m := w.tabs[0]!
  expect (!m.busy && !w.tabs[1]!.busy && w.toServer.isEmpty && m.status.pending == 0 && m.status.id == some 1) "caught up, no tab waits for a request"
  -- the times docs/SYNC.md states: a tick a second, ten seconds for an answer, three minutes without input
  expectEq (Sync.pollMs, Sync.giveUpMs, Sync.idleMs) (1000, 10000, 180000) "the tab's times are the documented ones"
  expectEq (Sync.maxPending, Proto.maxMsgs, Proto.maxMsgBytes) (500, 200, 1000) "so are the bound of its queue and the bounds of one request"
  -- a reply as a response; `more`: it says that the log goes on beyond its entries
  let reply (start : Nat) (entries : List (Nat × String)) (more : Bool := false) (epoch : Nat := 77) :=
    ok (Proto.encodeReply { epoch, start, more, entries })
  -- what a request says: its URL, where the tab is, and the messages it carries
  let said (cmd : Cmd Together.Msg) : List (String × Option (Nat × Nat × List String)) :=
    ((fetches 0 cmd #[]).map fun r => (r.url, (Proto.decodeRequest r.body).map fun q => (q.start, q.firstSeq, q.msgs))).toList
  -- a shared message is sent at once
  let (m1, cmd) := Together.program.update (.ui .leave) m
  expectEq (said cmd) [("sync", some (m.client.seen, m.client.acked, ["l"]))] "a shared message is sent at once"
  -- one request at a time: while it is in flight, neither a click nor a tick starts another
  let (m2, cmd) := Together.program.update (.ui (.take 1)) m1
  expect ((asks cmd).isEmpty && m2.status.pending == 2) "while a request is in flight, a click starts no second one"
  expect (ticks 3 m2).2.isEmpty "nor does a tick"
  -- nor does a join reply that still arrives (a tab that gave a `join` up and asked again can get
  -- two) end the wait: after it, neither a tick nor a click starts a request
  let (j2, cmd) := Together.program.update (.joined (ok "9 9 77")) m1
  expect (j2.busy && (asks cmd).isEmpty && (ticks 1 j2).2.isEmpty && (asks (Together.program.update (.ui (.take 1)) j2).2).isEmpty)
    "a join reply that reaches a joined tab does not end the wait for the request in flight"
  -- When a request follows a response at once: if and only if the response brought the tab log
  -- entries it did not have, and there is more to do: the reply says that the log goes on, or the
  -- tab still has messages to send. Each response below goes to a tab with nothing pending (`m0`,
  -- whose request a tick started) and to the tab with two messages pending (`m2`); `want` says
  -- which of the two asks again at once.
  let seen := m.client.seen
  let log := w.srv.room.seq.log.toList
  let m0 := (ticks 1 m).1
  let next (r : Response) : List String × List String :=
    (asks (Together.program.update (.synced r) m0).2, asks (Together.program.update (.synced r) m2).2)
  let one := [(2, "l")]
  for (what, r, want) in [
      -- new entries, and the log goes on: both ask again
      ("a reply with one new entry that says the log goes on", reply seen one true, (true, true)),
      ("a reply from the start of the log, one entry beyond what the tab has, that says the log goes on", reply 0 (log ++ one) true, (true, true)),
      -- new entries, and the log ends: only the tab that still has messages to send asks again
      ("a reply with one new entry that says the log ends", reply seen one, (false, true)),
      ("a reply from the start of the log, one entry beyond what the tab has, that says the log ends", reply 0 (log ++ one), (false, true)),
      -- nothing new: neither asks again, whatever the reply says
      ("a reply with nothing that says the log ends", reply seen [], (false, false)),
      ("a reply with nothing that says the log goes on", reply seen [] true, (false, false)),
      ("a reply with the entries the tab has that says the log goes on", reply 0 log true, (false, false)),
      ("a reply with the last entry the tab has that says the log goes on", reply (seen - 1) (log.drop (seen - 1)) true, (false, false)),
      ("a reply that leaves a gap and says the log goes on", reply (seen + 1) one true, (false, false)),
      ("a request that failed", failure 0, (false, false)),
      ("a refusal", failure 403 "unknown id or wrong secret", (false, false)),
      ("a server error with a reply for a body", { reply seen one true with ok := false, status := 500 }, (false, false)),
      ("an error page", ok "<html>502 Bad Gateway</html>", (false, false))] do
    expectEq (next r) (if want.1 then ["sync"] else [], if want.2 then ["sync"] else [])
      s!"{what}: which tab asks again at once (the one with nothing pending, the one with two messages pending)"
  -- a reply whose first row lacks the third field, or has another text in it, is ignored whole:
  -- its entry is not applied, the request is counted as failed, and nothing follows
  for head in [s!"77 {seen}", s!"77 {seen} 2", s!"77 {seen} true", s!"77 {seen} ", s!"77 {seen} 1 1"] do
    for tab in [m0, m2] do
      let (m', cmd) := Together.program.update (.synced (ok s!"{head}\n2 l")) tab
      expect (m'.client.seen == seen && m'.syncs == tab.syncs && m'.errors == tab.errors + 1 && !m'.busy && (asks cmd).isEmpty)
        s!"a reply whose first row is {head.quote} is ignored whole and not followed ({tab.status.pending} pending)"
  -- the request that follows says where the tab is now and carries what is still pending: here
  -- the reply confirmed the first of two messages
  let (_, cmd) := Together.program.update (.synced (reply seen [(1, "l")])) m2
  expectEq (said cmd) [("sync", some (seen + 1, m.client.acked + 1, ["t 1"]))]
    "a reply that confirms the first of two messages is followed at once by the request for the second"
  -- a reply that confirms the last pending message and says that the log ends is followed by none
  let (both, cmd) := Together.program.update (.synced (reply seen [(1, "l"), (1, "t 1")])) m2
  expect ((asks cmd).isEmpty && !both.busy && both.status.pending == 0 && both.client.seen == seen + 2)
    "a reply that confirms both messages and says the log ends is followed by no request"
  let (news, cmd) := Together.program.update (.synced (reply seen one true)) m0
  expectEq (said cmd) [("sync", some (seen + 1, m.client.acked, []))]
    "with nothing pending, the request after a reply that says the log goes on asks for the log from where the tab is now"
  -- the same reply once more, as when a response arrives twice: the tab has its entry by now, and
  -- that the reply says the log goes on does not count
  let (dup, cmd) := Together.program.update (.synced (reply seen one true)) news
  expect ((asks cmd).isEmpty && !dup.busy && dup.client.seen == seen + 1) "the same reply a second time is followed by no request"
  -- a reply with nothing leaves what is pending to the next tick, and to nothing else
  let (waiting, cmd) := Together.program.update (.synced (reply seen [])) m2
  expect ((asks cmd).isEmpty && !waiting.busy && waiting.status.pending == 2) "after a reply with nothing the tab waits for no request, with two messages pending"
  expect (asks (Together.program.update (.ui .resume) waiting).2).isEmpty "a UI message that stays in the tab does not send them"
  expectEq (ticks 1 waiting).2 ["sync"] "the next tick sends them"
  -- and so does the next shared message: it is sent at once, with the ones that waited
  expectEq (said (Together.program.update (.ui .leave) waiting).2) [("sync", some (seen, m.client.acked, ["l", "t 1", "l"]))]
    "a shared message is sent at once also while earlier ones wait, and its request carries them all"
  -- a tab that is several replies behind catches up with no tick in between, and asks nothing
  -- after the reply that says the log ends: a new tab on a log of `n` entries, in a room whose
  -- replies carry 8 at most (with 40 and with 8 entries, the last reply ends exactly where the
  -- log ends)
  let short : Limits := { maxReply := 8 }
  for (n, trips) in [(43, 6), (41, 6), (40, 5), (9, 2), (8, 1), (0, 1)] do
    let (filled, _) := ({ epoch := 5 } : Room).join short 1
    let (filled, _) := filled.sync short (Proto.encodeRequest { epoch := 5, id := 1, secret := 1, start := 0, firstSeq := 0, msgs := List.replicate n "l" })
    let (fresh, cmd) := Together.program.init ""
    let (_, fresh, urls) ← drive Together.app short filled fresh cmd
    expectEq (fresh.client.seen, urls.toList) (n, "join" :: List.replicate trips "sync")
      s!"a new tab reads a log of {n} entries in {trips} requests in a row, and asks nothing after the reply that says the log ends"
  -- a tab that only listens, in a room where another tab appends one entry during each of its
  -- round trips: every reply brings it an entry, says that the log ends, and is followed by
  -- nothing. One request per tick, however fast the log grows
  let (lr, listener) ← open_ Together.app lim { epoch := 5 }
  let writer : Proto.Join := { id := 2, secret := 4242, epoch := 5 }
  let (lr, a) := lr.join lim writer.secret
  expect (a == .joined writer) "the writer joins"
  let (counts, l', lr') := listening lim lr writer 0 1 30 listener
  expectEq (counts, l'.client.seen, lr'.seq.log.size) (List.replicate 30 1, 30, 30)
    "a tab that only listens while another appends one entry per round trip sends one request per tick"
  -- the same with a full reply of entries per round trip: each reply ends where the log ends
  let (counts, l', _) := listening short lr writer 0 short.maxReply 30 listener
  expectEq (counts, l'.client.seen) (List.replicate 30 1, 30 * short.maxReply)
    "a tab that gets a full reply of new entries per round trip sends one request per tick"
  -- more than one full reply of new entries at a tick: the tab reads them in requests in a row,
  -- and stops at the reply that says the log ends
  let (counts, l', _) := listening short lr writer 20 0 10 listener
  expectEq (counts, l'.client.seen) (List.replicate 10 3, 200)
    "a tab that finds 20 new entries at a tick, in a room whose replies carry 8, reads them in three requests in a row"
  -- a server that answers every request with the same reply, entries and all: only its first
  -- answer is news. That one is followed by a request if it says that the log goes on, or if the
  -- tab has messages to send; from then on the server is asked once per tick, whatever it says
  for (more, tab, first) in [(true, m, 2), (true, waiting, 2), (false, m, 1), (false, waiting, 2)] do
    expectEq (repeating (reply seen [(2, "t 1"), (2, "l")] more) 20 tab) (first :: List.replicate 19 1)
      s!"a server that repeats one reply with entries (the log goes on: {more}) is asked once per tick after its first answer ({tab.status.pending} pending)"
  -- a request that failed, or one answered with an error page, is counted, and no longer in flight
  for bad in [failure 0, failure 500 "busy", ok "<html>502 Bad Gateway</html>"] do
    let (m', _) := Together.program.update (.synced bad) m2
    expect (!m'.busy && m'.errors == m.errors + 1) s!"a request answered {bad.status} {bad.body.quote} is counted as failed, and the tab waits for it no longer"
  -- a UI message that stays in the tab starts no request
  expect (asks (Together.program.update (.ui .resume) m).2).isEmpty "a UI message that stays in the tab starts no request"
  -- the status says what the switch says, and counts what the tab has received
  let (off, _) := Together.program.update (.online false) m
  expect (m.status.online && !off.status.online) "the status says what the switch says"
  let (m', _) := Together.program.update (.synced (reply m.client.seen [(9, "t 1"), (9, "l")])) m
  expectEq m'.status.seen (m.client.seen + 2) "the status counts the entries received"
  -- while the switch is off, a reply that still arrives is dropped; its request no longer counts
  -- as in flight, so the tab asks at once when the switch is back on
  let (off, _) := Together.program.update (.online false) m1
  let (off, cmd) := Together.program.update (.synced (reply m.client.seen [(1, "l")] true)) off
  expect ((asks cmd).isEmpty && off.client.seen == m.client.seen && off.syncs == m.syncs && off.status.pending == 1)
    "offline, a reply that still arrives is dropped"
  expect (off.errors == m1.errors) "and is not counted as a failed request"
  -- so is the answer that the epoch is over: the tab learns it from the request it makes when
  -- the switch is back on
  let (off409, _) := Together.program.update (.synced (failure Proto.goneStatus "this epoch is over")) (Together.program.update (.online false) m1).1
  expect (!off409.status.lost) "offline, the answer that the epoch is over is dropped like any other"
  expectEq (said (Together.program.update (.online true) off).2) [("sync", some (m.client.seen, m.client.acked, ["l"]))]
    "back online, the tab asks at once, with what is pending"
  -- a lie: three visitors nobody knows take the one Door seat, in a reply from where the tab is
  let (m', _) := Together.program.update (.synced (reply m.client.seen [(7, "l"), (8, "t 0"), (9, "t 0"), (7, "t 1")])) m
  expect (m'.syncs == m.syncs + 1 && okB (Together.app.shown m')) s!"a forged reply is applied and the sheet stays valid ({(Together.app.shown m').render})"
  -- an error page, a refusal: nothing changes but the count of failed requests
  let (m', _) := Together.program.update (.synced (ok "<html>502 Bad Gateway</html>")) m
  expect ((Together.app.shown m').render == sheet && m'.errors == m.errors + 1) "an error page changes nothing on the sheet"
  let (m', _) := Together.program.update (.synced (failure 403 "unknown id or wrong secret")) m
  expect ((Together.app.shown m').render == sheet && m'.errors == m.errors + 1 && !m'.lost) "a refusal changes nothing on the sheet"
  -- only the status 409 tells a tab that its epoch is over: any other failure is a failed request
  -- and nothing else
  for status in [400, 404, 413, 429, 500, 503] do
    let (m', _) := Together.program.update (.synced (failure status "x")) m
    expect (!m'.lost && m'.errors == m.errors + 1) s!"an answer with status {status} is a failed request and nothing else"
  -- the status record counts both: a failed request, and a reply applied (one with nothing in it too)
  let (bad, _) := Together.program.update (.synced (failure 0)) m
  expectEq (bad.status.errors, bad.status.syncs) (m.errors + 1, m.syncs) "the status counts a failed request"
  let (good, _) := Together.program.update (.synced (reply seen [])) m
  expectEq (good.status.syncs, good.status.errors) (m.syncs + 1, m.errors) "the status counts a reply applied"
  -- a failed request is not a reply, whatever its body
  let (m', _) := Together.program.update (.synced { (reply m.client.seen [(9, "t 1")]) with ok := false, status := 500 }) m
  expect (m'.client.seen == m.client.seen && m'.syncs == m.syncs && m'.errors == m.errors + 1) "a failed sync request is not applied, whatever its body"
  -- a reply under another epoch is not applied: the tab gives the log up, entries or not
  let (m', _) := Together.program.update (.synced (reply m.client.seen [(2, "l")] true 78)) m
  expect (m'.lost && m'.client.seen == m.client.seen) "a reply under another epoch is not applied"
  expect (Together.program.update (.synced (reply m.client.seen [] false 78)) m).1.lost "nor is one without entries: the log is given up all the same"
  expect (Together.program.update (.synced (reply m.client.seen [(2, "l")] false 76)) m).1.lost "nor is a reply under an earlier epoch"
  -- a request with no answer is given up after `giveUpMs`: the tab counts a failed request and
  -- asks again, with the message still pending
  let patience := Sync.giveUpMs / Sync.pollMs
  let (hung, asked) := ticks (patience - 1) m1
  expect (asked.isEmpty && hung.busy && hung.errors == m.errors) "a request without an answer is waited for"
  let (again, cmd) := Together.program.update .tick hung
  expectEq (said cmd) [("sync", some (m.client.seen, m.client.acked, ["l"]))] s!"after {Sync.giveUpMs / 1000} s without an answer the tab asks again"
  expect (again.errors == m.errors + 1 && again.busy) "and counts a failed request"
  -- the clock of a request starts when the request is issued: the second one is waited for as long
  let (still, asked) := ticks (patience - 1) again
  expect (asked.isEmpty && still.busy && still.errors == m.errors + 1) "the request that follows is waited for as long"
  expectEq (ticks 1 still).2 ["sync"] "and given up in its turn"
  -- the tab recovers: the answer to the second request confirms the message, and the answer to
  -- the one it gave up, if it arrives after all, is taken like any other reply
  let (done, cmd) := Together.program.update (.synced (reply m.client.seen [(1, "l")])) again
  expect (done.status.pending == 0 && !done.busy && (asks cmd).isEmpty && done.client.seen == m.client.seen + 1)
    "the answer to the new request confirms the message, and nothing follows it: the log ends there and nothing is left to send"
  let (late, cmd) := Together.program.update (.synced (reply m.client.seen [(1, "l")])) done
  expect (late.client.seen == done.client.seen && late.status.pending == 0 && late.errors == done.errors && (asks cmd).isEmpty)
    "an answer to the request it gave up changes nothing after that, and is followed by no request"
  let (late, _) := Together.program.update (.synced (reply m.client.seen [(1, "l")])) again
  expect (late.client.seen == m.client.seen + 1 && late.status.pending == 0 && late.errors == again.errors) "and is taken like any other reply when it arrives first"
  -- a request without an answer is given up while the switch is off as well, and the switch back
  -- on asks at once
  let (darkHung, asked) := ticks patience (Together.program.update (.online false) m1).1
  expect (asked.isEmpty && !darkHung.busy && darkHung.errors == m.errors + 1) "a request without an answer is given up while the switch is off"
  expectEq (said (Together.program.update (.online true) darkHung).2) [("sync", some (m.client.seen, m.client.acked, ["l"]))]
    "and the switch back on asks at once, with what is pending"
  -- the clock starts with the request however long ago the last one was issued: after fifty ticks
  -- with the switch off, the request the switch starts is waited for like any other
  let (dark, asked) := ticks 50 (Together.program.update (.online false) m).1
  expect asked.isEmpty "a tab whose switch is off asks nothing"
  let (back, cmd) := Together.program.update (.online true) dark
  expectEq (asks cmd) ["sync"] "the switch back on, it asks at once"
  let (back, asked) := ticks (patience - 1) back
  expect (asked.isEmpty && back.busy && back.errors == m.errors) "and that request is waited for, however long ago the last one was issued"
  -- the same for the join request, from the start of a tab
  let (j, cmd) := Together.program.init ""
  expectEq (asks cmd) ["join"] "a new tab asks to join"
  let (j, asked) := ticks (patience - 1) j
  expect (asked.isEmpty && j.busy && j.errors == 0) "a join request without an answer is waited for"
  let (j, cmd) := Together.program.update .tick j
  expect (asks cmd == ["join"] && j.errors == 1) "then the tab counts a failed request and asks to join again"
  let (j, asked) := ticks (patience - 1) j
  expect (asked.isEmpty && j.busy && j.errors == 1) "and that request is waited for as long"
  let (j, cmd) := Together.program.update (.joined (ok "3 5 77")) j
  expect (said cmd == [("sync", some (0, 0, []))] && j.status.id == some 3) "once it has joined, the tab asks for the log at once"
  -- an idle tab asks once at every tick and not in between: each request is answered with
  -- nothing, which starts none. After `idleMs` without input it stops asking, and its timer stops
  let mut quiet := (Together.program.update (.ui .resume) m).1
  for _ in [0 : Sync.idleMs / Sync.pollMs - 1] do
    let (m', cmd) := Together.program.update .tick quiet
    expectEq (asks cmd) ["sync"] "an idle tab sends one request at a tick"
    let (m', cmd) := Together.program.update (.synced (reply m'.client.seen [])) m'
    expect (asks cmd).isEmpty "and none when the answer brings nothing"
    quiet := m'
  expect (!quiet.status.paused && ticking quiet && quiet.errors == m.errors) "until then it is not paused"
  let (paused, cmd) := Together.program.update .tick quiet
  expect (paused.status.paused && !ticking paused && (asks cmd).isEmpty) s!"after {Sync.idleMs / 1000} s without input the tab is paused and its timer stops"
  -- a paused tab issues nothing until the next input: not at a tick that still arrives, and not
  -- after a reply that brings it a new entry and says that the log goes on
  expect (ticks 5 paused).2.isEmpty "a paused tab issues nothing at a tick"
  let (p', cmd) := Together.program.update (.synced (reply paused.client.seen [(2, "l")] true)) { paused with busy := true }
  expect ((asks cmd).isEmpty && p'.client.seen == m.client.seen + 1 && p'.status.paused) "what still arrives is applied, and nothing is asked"
  let (resumed, cmd) := Together.program.update (.ui .resume) paused
  expectEq (asks cmd) ["sync"] "the next input resumes it: it asks at once"
  expect (!resumed.status.paused && ticking resumed && resumed.client.pending.isEmpty) "and its timer runs again"
  let (resumed, cmd) := Together.program.update (.ui .leave) paused
  expectEq (said cmd) [("sync", some (m.client.seen, m.client.acked, ["l"]))] "a click resumes it too, and is sent"
  expect (!resumed.status.paused && resumed.status.pending == 1) "with the click pending"
  let (dark, asked) := ticks (Sync.idleMs / Sync.pollMs) (Together.program.update (.online false) m).1
  expect (dark.status.paused && asked.isEmpty) "a tab whose switch is off pauses after the same time"
  -- so does a tab whose requests get no answer: giving a request up is not input. On the way it
  -- asks again each time it gives a request up, and not at the tick that pauses it
  let (stuck, asked) := ticks (Sync.idleMs / Sync.pollMs) (Together.program.update (.ui .resume) m0).1
  expect (stuck.status.paused && !ticking stuck) "a tab whose requests get no answer pauses after the same time"
  expectEq asked (List.replicate (Sync.idleMs / Sync.giveUpMs - 1) "sync") "having asked again once every ten seconds until then"
  -- the offline switch turned on resumes a paused tab: one that paused with its switch off, and
  -- one whose switch was on (the message counts as input whatever the switch said before)
  for (tab, was) in [(dark, "off"), (paused, "on")] do
    let (resumed, cmd) := Together.program.update (.online true) tab
    expectEq (asks cmd) ["sync"] s!"the switch turned on resumes a paused tab whose switch was {was}: it asks at once"
    expect (!resumed.status.paused && ticking resumed) s!"and its timer runs again (the switch was {was})"
  -- while a request of the tab is still in flight, the input that resumes it starts no second one
  for msg in [(.ui .resume : Together.Msg), .online true] do
    let (resumed, cmd) := Together.program.update msg { paused with busy := true }
    expect (!resumed.status.paused && (asks cmd).isEmpty) "a tab that is resumed while its request is in flight starts no second one"
  -- a UI message ends the pause of a tab whose switch is off too, but that tab asks nothing
  let (lit, cmd) := Together.program.update (.ui .resume) dark
  expect (!lit.status.paused && ticking lit && (asks cmd).isEmpty) "a UI message ends the pause of a tab whose switch is off, and asks nothing"
  -- the switch turned off is input too: it ends the pause of a tab whose switch was on, whose
  -- timer runs again, but the tab is switched off then and asks nothing
  let (offPaused, cmd) := Together.program.update (.online false) paused
  expect (!offPaused.status.paused && !offPaused.status.online && ticking offPaused && (asks cmd).isEmpty)
    "turning the switch off ends a paused tab's pause and takes it offline: its timer runs again, and it asks nothing"
  -- told that its epoch is over, a tab gives the log up; from then on it asks nothing, whatever comes
  let (gone, cmd) := Together.program.update (.synced (failure Proto.goneStatus "this epoch is over")) m1
  expect (gone.status.lost && !gone.busy && (asks cmd).isEmpty && !ticking gone) "told that its epoch is over, a tab gives the log up and stops its timer"
  -- no input restarts it, nor a tab that was paused when it was told so
  let pausedGone := (Together.program.update (.synced (failure Proto.goneStatus "this epoch is over")) { paused with busy := true }).1
  for (tab, what) in [(gone, "gone"), (pausedGone, "gone, and that was paused")] do
    for msg in [(.ui .resume : Together.Msg), .ui .leave, .online false, .online true, .tick, .synced (reply seen [(2, "l")] true)] do
      let (g, cmd) := Together.program.update msg tab
      expect (g.status.lost && (asks cmd).isEmpty && !ticking g) s!"a tab whose log is {what} starts no request, and its timer stays off"
  -- and it drops every `sync` response that still arrives. A late reply of its old epoch, from
  -- where the tab is, with an entry of a visitor it has not seen and the entry that would confirm
  -- its own pending message; a reply of a new epoch; a request that failed: none changes what
  -- the status counts or the sheet the tab shows
  for (what, late) in [("a late reply of its old epoch", reply seen [(9, "t 1"), (1, "l")] true),
                       ("a reply of a new epoch", reply 0 [(9, "t 1")] false 78), ("a request that failed", failure 0)] do
    let (g, cmd) := Together.program.update (.synced late) gone
    expectEq (g.status.seen, g.status.pending, g.status.syncs, g.status.replays, g.status.errors)
      (gone.status.seen, gone.status.pending, gone.status.syncs, gone.status.replays, gone.status.errors)
      s!"a tab whose log is gone drops {what}: entries received, messages pending, replies applied, replays and failed requests stay as they were"
    expect ((Together.app.shown g).render == (Together.app.shown gone).render && g.status.lost && (asks cmd).isEmpty)
      s!"a tab whose log is gone drops {what}: it shows the sheet it showed, and its log stays lost"
  -- the sheet's view says that the sheet is gone, and disables every button (a tab in use has some to click)
  expect (occurrences (Together.program.view gone).render "This sheet is gone" == 1 && allDisabled gone && !allDisabled m1)
    "the view of a tab whose log is gone says so and disables every button"
  -- the Leave button too, which only the row of a tab's own seat has: the tab that holds the Door
  -- seat, once its log is gone, and once its queue is full (of texts that are no messages of the sheet)
  let holder := if sheet.startsWith "0: 1" then w.tabs[0]! else w.tabs[1]!
  let goneHolder := (Together.program.update (.synced (failure Proto.goneStatus "this epoch is over")) holder).1
  let fullHolder := { holder with client := (List.replicate Sync.maxPending "x").foldl Client.act holder.client }
  expect (occurrences (Together.program.view holder).render "id=\"leave-0\"" == 1 && !allDisabled holder)
    "the tab that holds the Door seat has a Leave button to click"
  for (tab, what) in [(goneHolder, "whose log is gone"), (fullHolder, "whose queue is full")] do
    expect (tab.status.lost != tab.status.full && occurrences (Together.program.view tab).render "id=\"leave-0\"" == 1 && allDisabled tab)
      s!"the view of a seated tab {what} still has its Leave button, and disables it with every other button"
  -- the room starts over under the next epoch: the tabs say so, stop asking and take no clicks
  let w := { w with srv := { lim, room := w.srv.room.startOver }, toServer := #[], toTab := #[] }
  let (w, st) := feed w st 0 (.ui .leave)
  let (w, st, _) := settle w st 3
  expect (w.tabs.all (·.status.lost)) "after the room started over every tab knows its log is gone"
  expectEq w.srv.room.seq.log.size 0 "a tab of the old epoch puts nothing into the new log"
  -- from then on they ask nothing, whatever comes: answers, ticks, input, clicks
  let requests := st.requests
  let (w, st, _) := settle w st 3
  let (w, st) := feed w st 0 .tick
  let (w, st) := feed w st 0 (.ui (.take 2))
  expect (st.requests == requests && w.toServer.isEmpty) "a tab whose log is gone stops asking"
  expect (w.tabs[0]!.client.pending.length == 1 && !ticking w.tabs[0]!) "and takes no more clicks, and its timer stops"
  expectEq st.fails.count 0 "every check on the way"
  IO.println "scenarios: ok"

/-- The callback id of the most recent effect that starts with `pfx`. -/
def lastCb (r : Testing.Running) (pfx : String) : IO UInt32 := do
  let some e := (← r.dom.get).effects.reverse.find? (·.startsWith pfx) | throw (IO.userError s!"FAILED: no effect {pfx}")
  return (((e.drop pfx.length).toString.splitOn " ").headD "").toNat!.toUInt32

/-- The program under the real runtime (`LeanUI.start`) and the DOM model: the page shows the
`view` of the model that `update` gives, message after message. -/
def runtime : IO Unit := do
  let r ← Testing.run Together.program ""
  let model ← IO.mkRef (Together.program.init "").1
  let step (what : String) (msg : Together.Msg) (act : IO Unit) : IO Unit := do
    act
    model.modify fun m => (Together.program.update msg m).1
    r.check (Together.program.view (← model.get)) what
  -- the URLs of the requests so far
  let asked : IO (List String) := do
    return ((← r.dom.get).effects.filter (·.startsWith "fetch cb=")).toList.map fun e => (e.splitOn " ").getLast!
  r.check (Together.program.view (← model.get)) "first render"
  let effects := (← r.dom.get).effects
  expectEq (← asked) ["join"] "init asks to join"
  expect (effects.contains s!"interval {← lastCb r "interval "} {Sync.pollMs}") s!"init starts the timer ({effects})"
  let answer (pfx body : String) : IO Unit := do r.inst.callback (← lastCb r pfx) true s!"200\n{body}"
  step "joined" (.joined (Prog.ok "1 5 77")) (answer "fetch cb=" "1 5 77")
  expectEq (← asked) ["join", "sync"] "a joined tab asks for the log at once"
  let reply (start : Nat) (more : Bool) (entries : List (Nat × String)) := Proto.encodeReply { epoch := 77, start, more, entries }
  let got (what : String) (body : String) : IO Unit := step what (.synced (Prog.ok body)) (answer "fetch cb=" body)
  got "an empty log" (reply 0 false [])
  expectEq (← asked) ["join", "sync"] "an answer with nothing is followed by no request"
  step "a click shows at once" (.ui (.take 0)) (r.click "id" "take-0")
  expectEq (← asked) ["join", "sync", "sync"] "and is sent at once"
  got "confirmed" (reply 0 false [(1, "t 0")])
  expectEq (← asked) ["join", "sync", "sync"] "the answer that confirms it and says the log ends is followed by no request"
  step "a tick" .tick (do r.inst.callback (← lastCb r "interval ") true "")
  expectEq (← asked) ["join", "sync", "sync", "sync"] "a tick asks again"
  got "another visitor's seat" (reply 1 true [(2, "t 1")])
  expectEq (← asked) ["join", "sync", "sync", "sync", "sync"] "an answer with a new entry that says the log goes on is followed by a request at once"
  got "the rest of the log" (reply 2 false [(2, "l")])
  expectEq (← asked) ["join", "sync", "sync", "sync", "sync"] "and the answer to that one, which says the log ends, by none"
  expectEq ((Together.app.shown (← model.get)).render, (← model.get).status.pending) ("0: 1; 1: ; 2: ; 3: ", 0) "Visitor 1 holds the Door seat"
  IO.println "runtime: ok"

/-! ## Main -/

def main (args : List String) : IO UInt32 := do
  let long := args.contains "--long"
  let seed := (match args.dropWhile (· != "--seed") with | _ :: s :: _ => s.toNat? | _ => none).getD 1
  let f := if long then 20 else 1
  IO.println s!"leanui-sync-tests (seed {seed}{if long then ", long" else ""})"
  let rng : Rng := ⟨seed.toUInt64 * 2654435761 + 88172645463325252⟩
  formats rng
  room
  forged
  longOffline
  anyText
  contract
  scenarios
  runtime
  let mut bad : Array String := #[]
  let (core, rng) := (Core.run (100 * f) 1000).run rng
  IO.println "core: the proved functions and both sequencers, under a network that reorders, repeats and replays"
  core.report
  bad := bad ++ core.fails.first.map (s!"core: {·}") ++ (core.exercised.filter (·.2 == 0)).map fun (what, _) => s!"core: no {what}"
  if core.fails.count > 0 then bad := bad.push s!"core: {core.fails.count} failed checks"
  let (prog, rng) := (Prog.run (20 * f) 2000).run rng
  IO.println "program: the real Together program against the room, over the text format, with faults and forgeries"
  prog.report
  bad := bad ++ prog.fails.first.map (s!"program: {·}") ++ (prog.exercised.filter (·.2 == 0)).map fun (what, _) => s!"program: no {what}"
  if prog.fails.count > 0 then bad := bad.push s!"program: {prog.fails.count} failed checks"
  let (lies, _) := (Prog.lies (600 * f) 60).run rng
  IO.println "lies: the real program fed arbitrary messages"
  IO.println s!"  {lies.msgs} messages: {lies.joins} made a tab join, {lies.applied} were replies it applied ({lies.changed} changed the sheet it shows), {lies.lost} made it give the log up; failed checks {lies.fails.count}"
  bad := bad ++ lies.fails.first.map (s!"lies: {·}")
  for (what, n) in [("joins", lies.joins), ("replies applied", lies.applied), ("replies that changed the sheet", lies.changed), ("tabs that gave the log up", lies.lost)] do
    if n == 0 then bad := bad.push s!"lies: no {what}"
  if lies.fails.count > 0 then bad := bad.push s!"lies: {lies.fails.count} failed checks"
  IO.println s!"hash {fnv (fnv core.hash (toString prog.hash)) (toString lies.applied)}"
  for b in bad do IO.eprintln s!"FAILED: {b}"
  if bad.isEmpty then IO.println "all checks passed"
  return (if bad.isEmpty then 0 else 1)
