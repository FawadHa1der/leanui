module
public import LeanUI.Sync.Sequencer
public import LeanUI.Sync.Proto
/-!
# The room: the sequencer's side of the round trips, as pure functions

A room is one log and the tabs that may write to it. This module is everything a server decides
about a request, with no IO in it: a state (`Room`) and one function per kind of request, each
from a state to the new state and an answer.

* `Room.join`: a new id, with the secret the caller drew for it.
* `Room.sync`: a sync request, from its body. First the gate (`Room.admit`): small enough, a
  request, for this epoch, with the secret of its id. Then the work (`Room.accept`): submit the
  request's ops to the sequencer, all under the request's own id, and answer with a slice of the
  log, or hold the request if it may wait and there is nothing to return.
* `Room.resume`: a held request is answered.

`Room.Req` names the three, and `Room.step` applies one. `LeanUI.Server.Sync` is the HTTP route
around `Room.step`: it reads the body, applies the step to the state atomically, writes the
answer (`Answer.status`, `Answer.body`), and keeps a held request waiting until the room changes
or its time is up.

**Identity.** A tab is the id `join` gave it together with that id's secret. There is no login,
and a reload is a new tab. A request is admitted only with the secret of its id, and what it
submits goes under that id, so a tab cannot write as another tab without that tab's secret.

**Epochs.** One life of the log is an epoch. A server picks the first epoch of a room at random
(so that tabs of an earlier process are refused), and each time the room starts over the epoch
goes up by one. Every sync request carries its epoch, and one for another epoch is refused.
Nothing is kept: when the process ends, or the room starts over, the log is gone.

**Limits** (`Limits`). Every one is explicit, and what happens at each is crude:

* a body over `maxBytes`, or with more than `maxMsgs` messages, or with more than `maxMsgBytes`
  bytes of messages: refused. So no log entry is longer than `maxMsgBytes`;
* a reply carries at most `maxReply` entries: a tab that is further behind asks again;
* at most `maxWaiting` requests are held: one more that would wait is answered at once;
* after `maxIds` ids, the next `join` starts the room over, under the next epoch;
* a request that would make the log longer than `maxLog` starts the room over instead, and is
  told that its epoch is gone.

The products are what a server has to carry: a log holds up to `maxLog * maxMsgBytes` bytes of
messages (ten megabytes with the defaults), and a reply up to `maxReply * maxMsgBytes` (half a
megabyte), which escaping at most doubles on the wire.

A room that starts over drops its log and its ids, so every tab of the old epoch has to reload.
Anyone can bring that about, by joining `maxIds` times or by filling the log.

`LeanUI.Proofs.SyncRoom` proves what these functions do: a request that is not admitted changes
nothing; an admitted one does what the model sequencer does; for as long as an epoch lasts, a
request without the secret of an id leaves the entries under that id as they are (it can still
start the room over, which drops every entry); what the functions answer at each limit; and that
a room stays within its limits, the length of its entries included.
-/
@[expose] public section
namespace LeanUI.Sync

/-- The limits of a room. -/
structure Limits where
  /-- Bytes of one request body; a longer one is refused. The default (2,400) leaves room for
  the largest request a tab builds: `Proto.maxMsgBytes` bytes of messages, at most doubled by
  escaping, `Proto.maxMsgs` line breaks, and a first row, which has under 100 bytes with the
  other defaults. -/
  maxBytes : Nat := 2 * Proto.maxMsgBytes + Proto.maxMsgs + 200
  /-- Messages in one request; a request with more is refused. -/
  maxMsgs : Nat := Proto.maxMsgs
  /-- Bytes of the messages of one request together (as UTF-8, before escaping); a request with
  more is refused. A tab never sends more than the default (`Proto.request`). -/
  maxMsgBytes : Nat := Proto.maxMsgBytes
  /-- Log entries in one reply. -/
  maxReply : Nat := 500
  /-- Requests held at once (long poll). -/
  maxWaiting : Nat := 64
  /-- Ids given out in one epoch. -/
  maxIds : Nat := 1000
  /-- Log entries in one epoch. -/
  maxLog : Nat := 10000
  /-- How long a request is held at most, in milliseconds. Only the route uses it. Keep it well
  below the time after which a tab gives a request up (`giveUpMs` of `LeanUI.Sync.App`, 30 s). -/
  waitMs : Nat := 5000

/-- The state of a room: one life of one log, and who may write to it. -/
structure Room where
  /-- The life of the log: it goes up by one each time the room starts over. -/
  epoch : Nat
  /-- The sequencer: the log and its table of sequence numbers. -/
  seq : Sequencer String := {}
  /-- The secrets of the ids given out in this epoch: id `i + 1` has `secrets[i]`. -/
  secrets : Array Nat := #[]
  /-- How many requests are held now. -/
  waiting : Nat := 0

/-- What a room answers. -/
inductive Answer where
  /-- To `join`: the tab's id, its secret and the epoch. -/
  | joined (j : Proto.Join)
  /-- To a sync request: a slice of the log. -/
  | entries (r : Proto.Reply)
  /-- To a sync request that may wait, when there is nothing to return: it is held. `Room.resume`
  with the same `epoch` and `start` answers it later. -/
  | hold (epoch start : Nat)
  /-- The request is for another epoch: this log is not the one its tab replays. -/
  | gone
  /-- An id this epoch did not give out, or not the secret that goes with the id. -/
  | refused
  /-- The body is not a request. -/
  | malformed
  /-- The body is longer than `maxBytes`, or carries more than `maxMsgs` messages or more than
  `maxMsgBytes` bytes of them. -/
  | tooLarge
  deriving BEq

/-- The HTTP status of an answer. -/
def Answer.status : Answer → Nat
  | .joined _ | .entries _ => 200
  | .gone => Proto.goneStatus
  | .refused => 403
  | .malformed => 400
  | .tooLarge => 413
  -- never sent: a held request is answered by `Room.resume`
  | .hold .. => 500

/-- The body of an answer, in the text format of `LeanUI.Sync.Proto`. -/
def Answer.body : Answer → String
  | .joined j => Proto.encodeJoin j
  | .entries r => Proto.encodeReply r
  | .gone => "this epoch is over"
  | .refused => "unknown id or wrong secret"
  | .malformed => "not a sync request"
  | .tooLarge => "request too large"
  | .hold .. => "held"

namespace Room

/-- The room after it started over: the next epoch, an empty log, no ids, nothing held. -/
def startOver (st : Room) : Room := { epoch := st.epoch + 1 }

/-- `join`: the next id of this epoch, with `secret` (the caller draws it at random). If this
epoch has given out all its ids, the room starts over first. -/
def join (lim : Limits) (st : Room) (secret : Nat) : Room × Answer :=
  let st := if st.secrets.size < lim.maxIds then st else st.startOver
  let st := { st with secrets := st.secrets.push secret }
  (st, .joined { id := st.secrets.size, secret, epoch := st.epoch })

/-- Is `secret` the secret of the id `id` of this epoch? -/
def knows (st : Room) (id secret : Nat) : Bool := id != 0 && st.secrets[id - 1]? == some secret

/-- The gate of a sync request: the body is small enough, it is a request, it carries few enough
messages and few enough bytes of them, it is for this epoch, and it comes with the secret of its
id. -/
def admit (lim : Limits) (st : Room) (body : String) : Except Answer Proto.Request :=
  if lim.maxBytes < body.utf8ByteSize then .error .tooLarge
  else match Proto.decodeRequest body with
    | none => .error .malformed
    | some q =>
      if lim.maxMsgs < q.msgs.length then .error .tooLarge
      else if lim.maxMsgBytes < Proto.bytes q.msgs then .error .tooLarge
      else if q.epoch != st.epoch then .error .gone
      else if !st.knows q.id q.secret then .error .refused
      else .ok q

/-- An admitted request: its ops are submitted to the sequencer, in order, and the answer is the
log from where the tab is. If the request may wait and there is nothing to return, it is held
instead, unless `maxWaiting` requests are held already. If the ops would make the log longer than
`maxLog`, none is submitted and the room starts over. -/
def accept (lim : Limits) (st : Room) (q : Proto.Request) (wait : Bool) : Room × Answer :=
  let seq := q.ops.foldl Sequencer.submit st.seq
  if lim.maxLog < seq.log.size then (st.startOver, .gone)
  else
    let es := seq.slice q.start lim.maxReply
    if wait && es.isEmpty && st.waiting < lim.maxWaiting then
      ({ st with seq, waiting := st.waiting + 1 }, .hold st.epoch q.start)
    else ({ st with seq }, .entries { epoch := st.epoch, start := q.start, entries := es })

/-- A sync request, from its body. `wait`: the request may be held. -/
def sync (lim : Limits) (st : Room) (body : String) (wait : Bool) : Room × Answer :=
  match st.admit lim body with
  | .error a => (st, a)
  | .ok q => st.accept lim q wait

/-- A held request is answered: with the log from `start`, or with `gone` if the room started
over while it was held. -/
def resume (lim : Limits) (st : Room) (epoch start : Nat) : Room × Answer :=
  if st.epoch != epoch then (st, .gone)
  else ({ st with waiting := st.waiting - 1 },
        .entries { epoch, start, entries := st.seq.slice start lim.maxReply })

/-- A request to a room. -/
inductive Req where
  | join (secret : Nat)
  /-- A sync request with any body. `wait`: it may be held. -/
  | sync (body : String) (wait : Bool)
  /-- A held request is answered. -/
  | resume (epoch start : Nat)

/-- One request: the new state and the answer. This is the function a route applies. -/
def step (lim : Limits) (st : Room) : Req → Room × Answer
  | .join secret => st.join lim secret
  | .sync body wait => st.sync lim body wait
  | .resume epoch start => st.resume lim epoch start

end Room
end LeanUI.Sync
