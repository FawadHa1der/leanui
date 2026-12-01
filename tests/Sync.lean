module
public import LeanUI.Sync
public import LeanUI.Sync.Sequencer
public import LeanUI.Sync.App
public import LeanUI.Testing.Harness
public import Together
/-!
# leanui-sync-tests: shared state by replay, simulated

    leanui-sync-tests [--long] [--seed N]

Fixed scenarios, then three randomized suites on the Together sheet, deterministic from the seed.
They run the compiled code; the theorems they echo are in `LeanUI.Proofs.Sync` and
`LeanUI.Proofs.SyncApp`.

* **core**: rooms of six tabs on the proved functions (`Client.act`, `Client.outbox`,
  `Client.receive`) and both sequencers side by side (`Sequencer`, which a server runs, against
  the model `Server`), under a network that loses nothing but reorders, repeats and delays
  everything: ops arrive in any order, some several times; replies are slices taken at any time
  from any start (stale, overlapping, leaving a gap) and arrive in any order, some twice. A
  seventh id belongs to a tab that does not run the client: it submits ops of its own making,
  under its own id only (`Ev.inject` in the proofs). Every view any tab shows must keep the
  sheet's rule. At checkpoints: nothing a tab did is lost or
  doubled, the log holds each tab's messages once and in order, every screen is the replay of
  the prefix the tab has with its pending messages on top, a tab that is caught up with nothing
  pending shows the replay of the log, and delivering what is outstanding gets every tab there.
* **program**: tabs running the real `Together.program` (`Shared.program`: the round trips and
  the text format) against a sequencer, through a network that delays and reorders requests and
  responses, fails some requests, loses some responses after the sequencer acted on them, and
  answers some with an error page. One more id sends requests of its own making, under its own
  id only. Every sheet a tab shows must keep the rule, and no tab may
  have more than two requests unanswered. At checkpoints: nothing a tab's user did is lost or
  doubled on its screen; then, after a spell of fair delivery, every tab must be caught up and
  show the replay of the log, with everything its user did in the log once and in order.
* **lies**: the real program fed arbitrary messages: clicks, ticks, and responses of any status
  with bodies no honest sequencer would send (entries nobody logged, wrong ids, wrong starts).
  Only the sheet's rule is checked (that is all `Together.Proofs.program_ok` promises), and that
  no response changes the id of a tab that has joined.

Each suite prints counts of what it exercised, and the run fails if a count that a claim above
rests on is zero. The `hash` line covers every room's final sheet and log length, to compare two
builds of this program (a native one and a wasm one, say).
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

/-- The sheet's rule (`Together.Proofs.Ok`), evaluated: nobody holds two seats, and no shift,
whatever its number, has more people than seats. -/
def okB (s : Seats.State) : Bool :=
  let hs := Seats.holders s
  hs.eraseDups.length == hs.length && s.seats.all fun (k, _) => (Seats.taken k s).length ≤ Seats.cap k

def replay (log : List (Op String)) : Seats.State := Seats.wire.run Seats.wire.init (entries log)

instance : Inhabited (Client Seats.State String) := ⟨Client.new Seats.wire 0⟩
instance : Inhabited Response := ⟨{ ok := false, status := 0, body := "" }⟩

/-- Strings that do not decode. The last one has a line break: a log may hold it, but the text
format of the round trips cannot carry it, so the program suite does not put it in a message. -/
def junk : Array String := #["", "x", "t", "t -1", "t 1 2", "l l", "T 0", "t 0\nt 1"]

/-- A shared message as a tab logs it: mostly takes (shift 4 does not exist), some leaves. -/
def genMsg : SimM String := do
  if (← chance 6 20) then return Seats.enc .leave
  return Seats.enc (.take (← below 5))

/-! ## The core: the proved functions under a hostile network -/
namespace Core

/-- A reply in flight. -/
structure Flight where
  /-- Index of the tab it is for. -/
  tab : Nat
  start : Nat
  ops : List (Op String)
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
  let c' := c.receive Seats.wire fl.start fl.ops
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
    let ops := room.fast.slice start len
    let st := st.check (ops == room.model.slice start len) "the sequencer's slice is not the model's"
    let fl : Flight := { tab := i, start, ops, logLen := room.fast.log.size }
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
    let own := ownOps c.id log
    st := st.check ((ownOps c.id (log.take c.seen)).map (·.msg) ++ c.pending == sent)
      s!"tab {c.id}: its confirmed and pending messages are not what its user did"
    st := st.check (own.map (·.msg) == sent.take own.length && own.map (·.seq) == List.range own.length)
      s!"tab {c.id}: its log entries are not its first messages, once and in order"
    st := st.check ((c.view Seats.wire).seats ==
        (Seats.wire.run Seats.wire.init (entries (log.take c.seen) ++ c.pending.map fun m => (c.id, m))).seats)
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
        (ownOps c.id model.log).map (·.msg) == room.sent[i]!)
      s!"tab {c.id} is not caught up after delivering what was outstanding"
  return st

/-- End of a room: how many log entries did something, and the hash. -/
def finish (room : Room) (st : Stats) : Stats := Id.run do
  let mut st := st
  let mut s := Seats.wire.init
  for op in room.model.log do
    let s' := Seats.wire.step op.client op.msg s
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

/-! ## The real program against a sequencer, over the text format -/
namespace Prog

abbrev Tab := Sync.Model Seats.State Unit

instance : Inhabited Tab := ⟨(Together.program.init "").1⟩

/-- A request in flight, with the message its response becomes. -/
structure Req where
  tab : Nat
  url : String
  body : String
  k : Response → Together.Msg

instance : Inhabited Req := ⟨{ tab := 0, url := "", body := "", k := fun _ => .tick }⟩

/-- The requests a command starts. -/
partial def fetches (tab : Nat) : Cmd Together.Msg → Array Req → Array Req
  | .fetch r k, acc => acc.push { tab, url := r.url, body := r.body, k }
  | .batch cs, acc => cs.foldl (fun acc c => fetches tab c acc) acc
  | _, acc => acc

def ok (body : String) : Response := { ok := true, status := 200, body }
def failure (status : Nat) (body : String := "") : Response := { ok := false, status, body }

/-- Entries per reply: few, so a tab that is far behind needs several round trips. -/
def maxReply : Nat := 8

/-- The sequencer's side, as a server would do it: `join` hands out ids, `sync` submits the
request's ops and answers with a slice, and holds a waiting request that has nothing to return. -/
structure Srv where
  epoch : Nat
  seq : Sequencer String := {}
  ids : Nat := 0
  /-- Waiting requests held, each with the index its reply will start from. -/
  held : Array (Req × Nat) := #[]
  accepted : Nat := 0
  ignored : Nat := 0

def Srv.reply (sv : Srv) (start : Nat) : Response :=
  ok (Proto.encodeReply sv.epoch start (sv.seq.slice start maxReply))

/-- One request. `none`: it is held. -/
def Srv.answer (sv : Srv) (r : Req) : Srv × Option Response :=
  if r.url == "join" then
    ({ sv with ids := sv.ids + 1 }, some (ok (Proto.encodeJoin { id := sv.ids + 1, epoch := sv.epoch })))
  else match Proto.decodeRequest r.body with
    | none => (sv, some (failure 400 "malformed request"))
    | some q =>
      if q.epoch != sv.epoch || q.client == 0 || q.client > sv.ids then (sv, some (failure 409 "unknown epoch or client"))
      else
        let seq := q.ops.foldl Sequencer.submit sv.seq
        let grew := seq.log.size - sv.seq.log.size
        let sv := { sv with seq, accepted := sv.accepted + grew, ignored := sv.ignored + (q.ops.length - grew) }
        if (seq.slice q.start 1).isEmpty && r.url != "sync" then ({ sv with held := sv.held.push (r, q.start) }, none)
        else (sv, some (sv.reply q.start))

structure World where
  srv : Srv
  tabs : Array Tab
  /-- Ghost: the shared messages each tab's program accepted from its user. -/
  sent : Array (List String)
  toServer : Array Req := #[]
  toTab : Array (Req × Response) := #[]

/-- How many requests of tab `i` have no response delivered yet. -/
def World.unanswered (w : World) (i : Nat) : Nat :=
  (w.toServer.filter (·.tab == i)).size + (w.toTab.filter (·.1.tab == i)).size + (w.srv.held.filter (·.1.tab == i)).size

structure Stats where
  worlds : Nat := 0
  steps : Nat := 0
  acts : Nat := 0
  requests : Nat := 0
  /-- Requests that failed before the sequencer saw them; responses lost after it acted; responses
  replaced by an error page. -/
  failedBefore : Nat := 0
  lostAfter : Nat := 0
  errorPages : Nat := 0
  /-- Waiting requests the sequencer held; of those, answered because the log grew, and because
  their time was up. -/
  held : Nat := 0
  woken : Nat := 0
  timedOut : Nat := 0
  accepted : Nat := 0
  ignored : Nat := 0
  /-- Requests the rogue id made up, and its entries in the logs at the end. -/
  rogueRequests : Nat := 0
  rogueEntries : Nat := 0
  /-- Summed over the tabs at the end of a world, as the program counts them: replies applied,
  replays over other tabs' entries, failed requests. -/
  syncs : Nat := 0
  replays : Nat := 0
  errors : Nat := 0
  views : Nat := 0
  checkpoints : Nat := 0
  /-- Rounds of fair delivery the checkpoints needed, in total. -/
  rounds : Nat := 0
  logTotal : Nat := 0
  fails : Failures := {}
  hash : UInt64 := 14695981039346656037

def Stats.check (st : Stats) (ok : Bool) (what : String) : Stats := { st with fails := st.fails.check ok what }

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
  let st := { st with views := st.views + 1, requests := st.requests + (toServer.size - w.toServer.size) }
  let w := { w with tabs := w.tabs.set! i m', sent, toServer }
  (w, (st.check (okB (Together.app.shown m')) s!"tab {i} shows an invalid sheet").check (w.unanswered i ≤ 2)
        s!"tab {i} has more than two requests unanswered")

def World.new (epoch n : Nat) (st : Stats) : World × Stats := Id.run do
  let mut w : World := { srv := { epoch }, tabs := #[], sent := Array.replicate n [] }
  let mut st := st
  for i in [0:n] do
    -- odd tabs poll, even tabs use the default (long poll)
    let (m, cmd) := Together.program.init (if i % 2 == 1 then "poll" else "")
    w := { w with tabs := w.tabs.push m, toServer := fetches i cmd w.toServer }
    st := { st with views := st.views + 1 }.check (okB (Together.app.shown m)) "a tab starts with an invalid sheet"
  return (w, st)

/-- A request reaches the sequencer. If the log grew, the waiting requests held are answered. -/
def serve (w : World) (st : Stats) (r : Req) : World × Stats × Option Response :=
  let before := w.srv.seq.log.size
  let (srv, resp) := w.srv.answer r
  let st := { st with held := st.held + b2n resp.isNone }
  if srv.seq.log.size > before then
    let woken := srv.held.map fun (h, start) => (h, srv.reply start)
    ({ w with srv := { srv with held := #[] }, toTab := w.toTab ++ woken }, { st with woken := st.woken + woken.size }, resp)
  else ({ w with srv }, st, resp)

/-- In the randomized rooms, the first id is not a tab that runs the program: it is used by
something that sends requests of its own making. -/
def rogue : Nat := 1

/-- A click: mostly "Take a seat" (shift 4 does not exist), sometimes "Leave". -/
def click : SimM Together.Msg := do
  if (← chance 6 20) then return .ui .leave
  return .ui (.take (← below 5))

def step (w : World) (st : Stats) : SimM (World × Stats) := do
  let st := { st with steps := st.steps + 1 }
  let i ← below w.tabs.size
  let kind ← below 100
  if kind < 22 then return feed w { st with acts := st.acts + 1 } i (← click)
  else if kind < 37 then return feed w st i .tick
  else if kind < 39 then return feed w st i (.online !w.tabs[i]!.online)
  else if kind < 41 then
    -- the rogue id sends a request of its own making: any position, a first sequence number at
    -- or near the one the sequencer expects, messages of any kind (its response goes nowhere)
    let next := w.srv.seq.next.getD rogue 0
    let first ← match (← below 3) with
      | 0 => pure next
      | 1 => pure (next + 1)
      | _ => below (next + 2)
    let mut lines := [s!"{rogue} {← below (w.srv.seq.log.size + 2)} {first} {w.srv.epoch}"]
    for _ in [0:(← below 3) + 1] do
      lines := lines ++ [← (do if (← chance 1 4) then pure junk[(← below (junk.size - 1))]! else genMsg)]
    let (w, st, _) := serve w st { tab := w.tabs.size, url := "sync", body := "\n".intercalate lines, k := fun _ => .tick }
    return (w, { st with rogueRequests := st.rogueRequests + 1 })
  else if kind < 64 then
    -- a request reaches the sequencer (two times in three the oldest), or fails on the way
    if w.toServer.isEmpty then return (w, st)
    let j ← if (← chance 2 3) then pure 0 else below w.toServer.size
    let r := w.toServer[j]!
    let w := { w with toServer := w.toServer.eraseIdxIfInBounds j }
    if (← chance 1 20) then return ({ w with toTab := w.toTab.push (r, failure 0) }, { st with failedBefore := st.failedBefore + 1 })
    let (w, st, resp) := serve w st r
    match resp with
    | none => return (w, st)
    | some resp =>
      -- the response may be lost on the way back, or be an error page from something in between
      let fault ← below 40
      if fault < 2 then return ({ w with toTab := w.toTab.push (r, failure 0) }, { st with lostAfter := st.lostAfter + 1 })
      if fault == 2 then return ({ w with toTab := w.toTab.push (r, failure 502 "<html>502 Bad Gateway</html>") }, { st with errorPages := st.errorPages + 1 })
      if fault == 3 then return ({ w with toTab := w.toTab.push (r, ok "<html>Please log in</html>") }, { st with errorPages := st.errorPages + 1 })
      return ({ w with toTab := w.toTab.push (r, resp) }, st)
  else if kind < 95 then
    -- a response reaches its tab: any order
    if w.toTab.isEmpty then return (w, st)
    let j ← below w.toTab.size
    let (r, resp) := w.toTab[j]!
    return feed { w with toTab := (w.toTab.set! j w.toTab.back!).pop } st r.tab (r.k resp)
  else
    -- a waiting request's time is up: it is answered with what there is
    if w.srv.held.isEmpty then return (w, st)
    let j ← below w.srv.held.size
    let (r, start) := w.srv.held[j]!
    return ({ w with srv := { w.srv with held := w.srv.held.eraseIdxIfInBounds j }, toTab := w.toTab.push (r, w.srv.reply start) },
            { st with timedOut := st.timedOut + 1 })

def World.settled (w : World) : Bool :=
  w.tabs.all fun m => m.joined && m.client.pending.isEmpty && m.client.seen == w.srv.seq.log.size

/-- A spell of fair delivery: every tab online; then, round after round, every request reaches
the sequencer, every waiting request's time is up, every response reaches its tab, and every tab
ticks. `false` if the tabs are not all caught up after 40 rounds. -/
def settle (w : World) (st : Stats) : World × Stats × Bool := Id.run do
  let mut w := w
  let mut st := st
  for i in [0:w.tabs.size] do
    (w, st) := feed w st i (.online true)
  for _ in [0:40] do
    st := { st with rounds := st.rounds + 1 }
    let reqs := w.toServer
    w := { w with toServer := #[] }
    for r in reqs do
      let (w', st', resp) := serve w st r
      w := match resp with
        | some resp => { w' with toTab := w'.toTab.push (r, resp) }
        | none => w'
      st := st'
    st := { st with timedOut := st.timedOut + w.srv.held.size }
    w := { w with srv := { w.srv with held := #[] }, toTab := w.toTab ++ w.srv.held.map fun (r, start) => (r, w.srv.reply start) }
    let resps := w.toTab
    w := { w with toTab := #[] }
    for (r, resp) in resps do
      (w, st) := feed w st r.tab (r.k resp)
    if w.settled then return (w, st, true)
    for i in [0:w.tabs.size] do
      (w, st) := feed w st i .tick
  return (w, st, false)

/-- Mid-flight: nothing a tab's user did is lost or doubled on its screen. Then, after a spell of
fair delivery: every tab is caught up, shows the replay of the log, and finds everything its user
did in the log, once and in order. -/
def checkpoint (w : World) (st : Stats) : World × Stats := Id.run do
  let mut st := { st with checkpoints := st.checkpoints + 1 }
  let log := w.srv.seq.log.toList
  for i in [0:w.tabs.size] do
    let m := w.tabs[i]!
    st := st.check (!m.lost) s!"tab {i} gave the log up for lost"
    st := st.check ((ownOps m.client.id (log.take m.client.seen)).map (·.msg) ++ m.client.pending == w.sent[i]!)
      s!"tab {i}: its confirmed and pending messages are not what its user did"
  let (w, st', settled) := settle w st
  st := st'.check settled "the tabs are not all caught up after 40 rounds of fair delivery"
  let log := w.srv.seq.log.toList
  let truth := replay log
  for i in [0:w.tabs.size] do
    let m := w.tabs[i]!
    st := st.check ((Together.app.shown m).seats == truth.seats) s!"tab {i} is caught up and does not show the replay of the log"
    let own := ownOps m.client.id log
    st := st.check (own.map (·.msg) == w.sent[i]! && own.map (·.seq) == List.range own.length)
      s!"tab {i}: the log does not hold what its user did, once and in order"
  return (w, st)

def runWorld (epoch steps : Nat) (st : Stats) : SimM Stats := do
  let (w, st) := World.new epoch 5 st
  -- the sequencer has given the rogue its id already; the five tabs get the next ones
  let mut w := { w with srv := { w.srv with ids := rogue } }
  let mut st := st
  for e in [0:steps] do
    (w, st) ← step w st
    if (e + 1) % (steps / 4) == 0 then (w, st) := checkpoint w st
  for m in w.tabs do
    st := { st with syncs := st.syncs + m.syncs, replays := st.replays + m.replays, errors := st.errors + m.errors }
  return { st with worlds := st.worlds + 1, accepted := st.accepted + w.srv.accepted, ignored := st.ignored + w.srv.ignored,
                   rogueEntries := st.rogueEntries + countOwn rogue w.srv.seq.log.toList,
                   logTotal := st.logTotal + w.srv.seq.log.size,
                   hash := fnv (fnv st.hash (replay w.srv.seq.log.toList).render) (toString w.srv.seq.log.size) }

def run (worlds steps : Nat) : SimM Stats := do
  let mut st : Stats := {}
  for k in [0:worlds] do
    st ← runWorld (1000 + k) steps st
  return st

/-- The counts the suite's claims rest on: each must be positive. -/
def Stats.exercised (st : Stats) : List (String × Nat) :=
  [("ops accepted", st.accepted), ("ops sent again and ignored", st.ignored),
   ("requests that failed on the way", st.failedBefore), ("responses lost after the sequencer acted", st.lostAfter),
   ("error pages", st.errorPages), ("waiting requests answered because the log grew", st.woken),
   ("waiting requests answered because their time was up", st.timedOut),
   ("replays over other tabs' entries", st.replays), ("failed requests counted by the tabs", st.errors),
   ("log entries of the rogue id", st.rogueEntries)]

def Stats.report (st : Stats) : IO Unit := do
  IO.println s!"  {st.worlds} rooms of 5 tabs, {st.steps} steps, {st.acts} clicks, {st.requests} requests, {st.logTotal} log entries"
  IO.println s!"  ops accepted {st.accepted}, sent again and ignored {st.ignored}; requests failed on the way {st.failedBefore}, responses lost {st.lostAfter}, error pages {st.errorPages}"
  IO.println s!"  the rogue id: {st.rogueRequests} requests of its own making, {st.rogueEntries} log entries"
  IO.println s!"  waiting requests held {st.held}: {st.woken} answered because the log grew, {st.timedOut} because their time was up"
  IO.println s!"  the tabs counted {st.syncs} replies applied, {st.replays} replays over other tabs' entries, {st.errors} failed requests"
  IO.println s!"  sheets checked {st.views}; checkpoints {st.checkpoints}, {st.rounds} rounds of fair delivery in all; failed checks {st.fails.count}"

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
  let body ← match (← below 6) with
    | 0 => pure "<html>502 Bad Gateway</html>"
    | 1 => pure ""
    | 2 => pure s!"{← below 6} {if (← chance 3 4) then m.epoch else m.epoch + 1}"
    | _ => do
      -- a well-formed reply, mostly for the tab's epoch and from where it is, so that it applies;
      -- its entries were never logged by anyone, and some are under the tab's own id
      let mut ops := []
      for _ in [0:(← below 6)] do
        ops := { client := ← below 6, seq := ← below 4, msg := ← (do if (← chance 1 6) then pure junk[(← below (junk.size - 1))]! else genMsg) } :: ops
      let start ← if (← chance 3 4) then pure m.client.seen else below (m.client.seen + 3)
      pure (Proto.encodeReply (if (← chance 19 20) then m.epoch else m.epoch + 1) start ops)
  return { ok := status == 200, status, body }

/-- The real program fed arbitrary messages, from `init`. Only the sheet's rule is checked, and
that a tab that has joined keeps its id. -/
def lies (runs len : Nat) : SimM LieStats := do
  let mut st : LieStats := {}
  for r in [0:runs] do
    let mut m := (Together.program.init (if r % 2 == 1 then "poll" else "")).1
    for _ in [0:len] do
      let kind ← below 10
      let msg : Together.Msg ←
        if kind < 3 then click
        else if kind == 3 then pure .tick
        else if kind == 4 then (do pure (.online (← chance 4 5)))
        else if kind == 5 then (do pure (.joined (← lie m)))
        else if kind < 8 then (do pure (.synced (← lie m)))
        else (do pure (.polled (← lie m)))
      let m' := (Together.program.update msg m).1
      st := { st with
        msgs := st.msgs + 1, joins := st.joins + b2n (m'.joined && !m.joined),
        applied := st.applied + (m'.syncs - m.syncs), lost := st.lost + b2n (m'.lost && !m.lost),
        changed := st.changed + b2n (m'.syncs > m.syncs && (Together.app.shown m').seats != (Together.app.shown m).seats),
        fails := (st.fails.check (okB (Together.app.shown m')) "a tab shows an invalid sheet after a lie").check
          (!m.joined || (m'.joined && m'.client.id == m.client.id)) "a response changed the id of a tab that had joined" }
      m := m'
  return st

end Prog

/-! ## Fixed scenarios -/

def expect (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError s!"FAILED: {what}")

def expectEq [BEq α] [ToString α] (got want : α) (what : String) : IO Unit :=
  unless got == want do throw (IO.userError s!"FAILED: {what}\n  got:  {got}\n  want: {want}")

instance : ToString (Op String) := ⟨Proto.encodeOp⟩

/-- The sheet's steps, its codec, and the text format of the round trips. -/
def formats : IO Unit := do
  -- a take, a take in a full shift, a take by a seated visitor, a leave, a leave by nobody
  expectEq (Seats.machine.run Seats.machine.init [(1, .take 1), (2, .take 1), (3, .take 1), (2, .take 0), (4, .take 0),
      (5, .take 0), (1, .leave), (9, .leave), (3, .take 1), (6, .take 4)]).render "0: 4; 1: 2, 3; 2: ; 3: " "the sheet's steps"
  for m in [Seats.Msg.leave, .take 0, .take 3, .take 4, .take 1234567] do
    expect ((Seats.dec (Seats.enc m)).map Seats.enc == some (Seats.enc m)) s!"codec round trip of {Seats.enc m}"
  for s in junk do
    expect (Seats.dec s).isNone s!"{s.quote} decodes"
  -- join
  expectEq ((Proto.decodeJoin (Proto.encodeJoin { id := 7, epoch := 123456789 })).map fun j => (j.id, j.epoch)) (some (7, 123456789)) "join round trip"
  expect (Proto.decodeJoin "<html>").isNone "an error page is not a join reply"
  -- a request carries the tab's position and its pending messages as ops numbered from `acked`
  let c : Client Seats.State String := { Client.new Seats.wire 3 with seen := 40, acked := 5, pending := ["t 0", "l", "", "t 2"] }
  match Proto.decodeRequest (Proto.encodeRequest 99 c) with
  | none => throw (IO.userError "FAILED: a request does not decode")
  | some q =>
    expectEq (q.client, q.start, q.epoch) (3, 40, 99) "request head"
    expectEq q.ops c.outbox "a request carries the outbox"
  let idle : Client Seats.State String := { Client.new Seats.wire 3 with seen := 40, acked := 5 }
  expectEq ((Proto.decodeRequest (Proto.encodeRequest 99 idle)).map (·.ops)) (some []) "a request with nothing pending"
  -- a long pending queue goes out as a prefix that fits the budget
  let big : Client Seats.State String := { Client.new Seats.wire 3 with pending := List.replicate 20000 "t 1" }
  let body := Proto.encodeRequest 1 big
  match Proto.decodeRequest body with
  | none => throw (IO.userError "FAILED: a big request does not decode")
  | some q =>
    expect (q.ops.length == Proto.maxRequestBytes / 4 && body.utf8ByteSize ≤ Proto.maxRequestBytes + 64)
      s!"a big request carries a bounded prefix ({q.ops.length} ops, {body.utf8ByteSize} bytes)"
    expectEq q.ops (big.outbox.take q.ops.length) "the prefix is the head of the outbox"
  let huge : Client Seats.State String := { Client.new Seats.wire 3 with pending := ["".pushn 'x' 100000, "l"] }
  expectEq ((Proto.decodeRequest (Proto.encodeRequest 1 huge)).map (·.ops.length)) (some 1) "a message over the budget goes out alone"
  -- a reply
  let ops : List (Op String) := [⟨1, 0, "t 0"⟩, ⟨2, 0, ""⟩, ⟨1, 1, "a b  c"⟩, ⟨3, 7, "l"⟩]
  expectEq ((Proto.decodeReply (Proto.encodeReply 5 17 ops)).map fun r => (r.epoch, r.start, r.ops)) (some (5, 17, ops)) "reply round trip"
  expectEq ((Proto.decodeReply (Proto.encodeReply 5 17 [])).map fun r => (r.epoch, r.start, r.ops)) (some (5, 17, [])) "empty reply round trip"
  expect (Proto.decodeReply "5 17\n1 0 t 0\nx 1 l").isNone "a reply with a malformed line is refused whole"
  -- a long reply is decoded and received in one piece (no recursion as deep as the reply is long)
  let long : List (Op String) := (List.range 20000).map fun k => ⟨k % 7 + 1, k / 7, if k % 3 == 0 then "l" else s!"t {k % 5}"⟩
  match Proto.decodeReply (Proto.encodeReply 5 0 long) with
  | none => throw (IO.userError "FAILED: a long reply does not decode")
  | some r =>
    let c := (Client.new Seats.wire 3).receive Seats.wire r.start r.ops
    expect (c.seen == 20000 && c.acked == countOwn 3 long && (c.view Seats.wire).seats == (replay long).seats) "a long reply is received whole"
  expect (Proto.decodeReply "<html>502 Bad Gateway</html>").isNone "an error page is not a reply"
  IO.println "sheet and formats: ok"

open Prog in
/-- Two tabs through the real program and a sequencer, by hand. -/
def scenarios : IO Unit := do
  let (w, st) := World.new 77 2 {}
  -- nothing shared can be done before the tab has an id
  let (w, st) := feed w st 0 (.ui (.take 0))
  expect (w.tabs[0]!.client.pending.isEmpty && w.tabs[0]!.status.id.isNone) "a click before join is dropped"
  -- a failed request is not a join reply, whatever its body
  let (m', _) := Together.program.update (.joined (failure 500 "3 77")) w.tabs[0]!
  expect (!m'.joined && m'.errors == 1 && !m'.busy) "a failed join request does not join"
  let (w, st, settled) := settle w st
  expect settled "two tabs join"
  expectEq (w.tabs.map (·.status.id)).toList [some 1, some 2] "ids from the sequencer"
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
  let sheet := (replay w.srv.seq.log.toList).render
  expectEq w.srv.seq.log.size 2 "both takes are in the log"
  expect (sheet == "0: 1; 1: ; 2: ; 3: " || sheet == "0: 2; 1: ; 2: ; 3: ") s!"one visitor holds the Door seat ({sheet})"
  expectEq (w.tabs.map fun m => (Together.app.shown m).render).toList [sheet, sheet]
    "caught up with nothing pending, both tabs show the replay of the log"
  let m := w.tabs[0]!
  -- a reply with no entries is not followed by a request; the next tick asks again
  let empty := ok (Proto.encodeReply 77 m.client.seen [])
  let (idle, cmd) := Together.program.update (.polled empty) { m with polling := true }
  expect ((fetches 0 cmd #[]).isEmpty && !idle.polling) "a waiting request answered with nothing is not issued again at once"
  expectEq ((fetches 0 (Together.program.update .tick idle).2 #[]).map (·.url)).toList [s!"sync?wait={Sync.waitMs}"] "the next tick issues it again"
  let (_, cmd) := Together.program.update (.synced empty) { m with client := m.client.act "l", busy := true }
  expect (fetches 0 cmd #[]).isEmpty "a reply with nothing is not followed by a request at once, even with messages pending"
  -- a reply with entries is: there may be more
  let (_, cmd) := Together.program.update (.polled (ok (Proto.encodeReply 77 m.client.seen [⟨2, 1, "l"⟩]))) { m with polling := true }
  expectEq ((fetches 0 cmd #[]).map (·.url)).toList [s!"sync?wait={Sync.waitMs}"] "a waiting request answered with entries is issued again at once"
  -- while the switch is off, a reply that still arrives is dropped
  let (m', _) := Together.program.update (.polled (ok (Proto.encodeReply 77 m.client.seen [⟨2, 1, "l"⟩]))) { m with online := false }
  expect (m'.client.seen == m.client.seen && m'.syncs == m.syncs) "offline, a reply that still arrives is dropped"
  -- a lie: three visitors nobody knows take the one Door seat, in a reply from where the tab is
  let forged := Proto.encodeReply 77 m.client.seen [⟨7, 0, "l"⟩, ⟨8, 0, "t 0"⟩, ⟨9, 0, "t 0"⟩, ⟨7, 1, "t 1"⟩]
  let (m', _) := Together.program.update (.synced (ok forged)) m
  expect (m'.syncs == m.syncs + 1 && okB (Together.app.shown m')) s!"a forged reply is applied and the sheet stays valid ({(Together.app.shown m').render})"
  -- an error page changes nothing but the count of failed requests
  let (m', _) := Together.program.update (.polled (ok "<html>502 Bad Gateway</html>")) m
  expect ((Together.app.shown m').render == sheet && m'.errors == m.errors + 1) "an error page changes nothing on the sheet"
  -- a reply under another epoch is not applied: the tab gives the log up
  let (m', _) := Together.program.update (.synced (ok (Proto.encodeReply 78 m.client.seen [⟨2, 1, "l"⟩]))) m
  expect (m'.lost && m'.client.seen == m.client.seen) "a reply under another epoch is not applied"
  -- the sequencer starts over under a new epoch: the tabs say so, stop asking and take no clicks
  let w := { w with srv := { epoch := 78 }, toServer := #[], toTab := #[] }
  let (w, st) := feed w st 0 (.ui .leave)
  let (w, st, _) := settle w st
  expect (w.tabs.all (·.status.lost)) "after a restart every tab knows the log is lost"
  expectEq w.srv.seq.log.size 0 "a tab of the old log puts nothing into the new one"
  let asked := w.toServer.size
  let (w, st) := feed w st 0 .tick
  let (w, st) := feed w st 0 (.ui (.take 2))
  expect (w.toServer.size == asked && w.tabs[0]!.client.pending.length == 1) "a tab whose log is lost stops asking and takes no more clicks"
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
  r.check (Together.program.view (← model.get)) "first render"
  let effects := (← r.dom.get).effects
  expect (effects.any (·.endsWith " POST join")) s!"init asks to join ({effects})"
  expect (effects.contains s!"interval {← lastCb r "interval "} {Sync.retryMs}") s!"init starts the timer ({effects})"
  let answer (pfx body : String) : IO Unit := do r.inst.callback (← lastCb r pfx) true s!"200\n{body}"
  step "joined" (.joined (Prog.ok "1 77")) (answer "fetch cb=" "1 77")
  expect ((← r.dom.get).effects.back? == some s!"fetch cb={← lastCb r "fetch cb="} POST sync?wait={Sync.waitMs}") "a joined tab opens its waiting request"
  step "a click shows at once" (.ui (.take 0)) (r.click "id" "take-0")
  expect ((← r.dom.get).effects.back? == some s!"fetch cb={← lastCb r "fetch cb="} POST sync") "and is sent at once"
  let reply := Proto.encodeReply 77 0 [⟨1, 0, "t 0"⟩]
  step "confirmed" (.synced (Prog.ok reply)) (answer "fetch cb=" reply)
  step "a tick" .tick (do r.inst.callback (← lastCb r "interval ") true "")
  expectEq ((Together.app.shown (← model.get)).render, (← model.get).status.pending) ("0: 1; 1: ; 2: ; 3: ", 0) "Visitor 1 holds the Door seat"
  IO.println "runtime: ok"

/-! ## Main -/

def main (args : List String) : IO UInt32 := do
  let long := args.contains "--long"
  let seed := (match args.dropWhile (· != "--seed") with | _ :: s :: _ => s.toNat? | _ => none).getD 1
  let f := if long then 20 else 1
  IO.println s!"leanui-sync-tests (seed {seed}{if long then ", long" else ""})"
  formats
  scenarios
  runtime
  let rng : Rng := ⟨seed.toUInt64 * 2654435761 + 88172645463325252⟩
  let mut bad : Array String := #[]
  let (core, rng) := (Core.run (100 * f) 1000).run rng
  IO.println "core: the proved functions and both sequencers, under a network that reorders, repeats and replays"
  core.report
  bad := bad ++ core.fails.first.map (s!"core: {·}") ++ (core.exercised.filter (·.2 == 0)).map fun (what, _) => s!"core: no {what}"
  if core.fails.count > 0 then bad := bad.push s!"core: {core.fails.count} failed checks"
  let (prog, rng) := (Prog.run (20 * f) 2000).run rng
  IO.println "program: the real Together program against a sequencer, over the text format, with faults"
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
