module
public import LeanUI.Sync
/-!
# Shared state by replay: the text format of the round trips

A tab talks to the sequencer with two kinds of request. Both sides use this module, so there is
one place that knows the format.

A body is **rows** separated by line breaks; a row is **fields** separated by single spaces; a
field is a decimal number or an escaped message. `escape` writes a backslash as `\\`, a line
break as `\n` and a space as `\s`, so a field holds neither a space nor a line break whatever the
message is, and a message with a line break stays one message.

* `join`: the reply is one row, `<id> <secret> <epoch>` (`Join`): the tab's id, the secret that
  goes with it, and the epoch of the log.
* `sync`: one request does both directions, "my pending messages; the log from where I am". The
  request (`Request`) is the row `<epoch> <id> <secret> <start> <firstSeq>` and then one row per
  pending message it carries; the message in row `k` is the tab's op number `firstSeq + k`. The
  reply (`Reply`) is the row `<epoch> <start> <more>` and then one row `<sender> <message>` per
  log entry, from index `start`. `more` is `1` if the log goes on beyond the last entry of the
  reply (the sequencer cut the reply at its limit) and `0` if the reply reaches the end of the
  log; no other text stands for either.

`epoch` names one life of the log. A sequencer that lost its log, or started it over, answers
under another epoch and refuses requests made for the old one, so a tab of the old log cannot put
messages into the new one. It refuses them with the status `goneStatus`, the one status a tab
acts on; the statuses of all answers are `Answer.status` in `LeanUI.Sync.Room`.

**Proved** (`LeanUI.Proofs.SyncProto`): decoding what was encoded gives it back, for every join
reply, every request and every reply, whatever text the messages hold (`decodeJoin_encodeJoin`,
`decodeRequest_encodeRequest`, `decodeReply_encodeReply`); and a request built from a tab
(`request`) carries a prefix of that tab's `Client.outbox` (`request_ops_prefix`), of at most
`maxMsgs` messages and `maxMsgBytes` bytes (`request_fits`).

**Not proved**: anything about a body that no encoder wrote. The decoders refuse what they
cannot read whole; numbers are read with `String.toNat?`, which also takes `07` and `1_0` (the
field `more` is read to the letter). What a tab does with a reply that a sequencer did not write
is the business of `LeanUI.Proofs.SyncApp`: it cannot make the tab show a state that breaks an
app's rule, and it can break everything else (delivery, agreement between tabs, and that nothing
a user did is lost or doubled). Also not proved: that the bytes of a body arrive unchanged, which
is HTTP's and the browser's part.
-/
@[expose] public section
namespace LeanUI.Sync.Proto

/-! ## Fields and rows -/

/-- One character of a message as it is written into a field. -/
def escapeChar (c : Char) : List Char :=
  if c = '\\' then ['\\', '\\'] else if c = '\n' then ['\\', 'n'] else if c = ' ' then ['\\', 's'] else [c]

/-- A message as a field: no space and no line break in it. -/
def escape (s : String) : String := String.ofList (s.toList.flatMap escapeChar)

/-- Reading a field one character at a time: the message so far (reversed), and whether the last
character was a backslash that opens an escape. -/
def unescapeStep (st : List Char × Bool) (c : Char) : List Char × Bool :=
  if st.2 then ((if c = 'n' then '\n' else if c = 's' then ' ' else c) :: st.1, false)
  else if c = '\\' then (st.1, true)
  else (c :: st.1, false)

/-- The message a field holds. Total: a backslash before any other character stands for that
character, and one at the very end is dropped. -/
def unescape (s : String) : String := String.ofList (s.toList.foldl unescapeStep ([], false)).1.reverse

/-- Rows of fields as text. -/
def encodeRows (rows : List (List String)) : String :=
  "\n".intercalate (rows.map fun row => " ".intercalate row)

/-- Text as rows of fields: split at every line break, then at every space. -/
def decodeRows (s : String) : List (List String) :=
  ((s.split '\n').toList.map (·.copy)).map fun row => (row.split ' ').toList.map (·.copy)

/-! ## Join -/

/-- The reply to `join`. -/
structure Join where
  /-- The tab's id. -/
  id : Nat
  /-- The secret every later request of this tab must carry. -/
  secret : Nat
  /-- The epoch of the log the tab joined. -/
  epoch : Nat
  deriving BEq

def encodeJoin (j : Join) : String := encodeRows [[toString j.id, toString j.secret, toString j.epoch]]

def decodeJoin (body : String) : Option Join :=
  match decodeRows body with
  | [[i, s, e]] => do
    let id ← i.toNat?
    let secret ← s.toNat?
    let epoch ← e.toNat?
    some { id, secret, epoch }
  | _ => none

/-! ## Sync: the request -/

/-- How many messages one request carries at most. -/
def maxMsgs : Nat := 200

/-- How many bytes of messages (as UTF-8, before escaping) one request carries at most. No
message a tab queues may be longer than this: it could never be sent. -/
def maxMsgBytes : Nat := 1000

/-- The HTTP status that tells a tab that the epoch of its request is over: the one status a tab
acts on (it gives its log up for lost). -/
def goneStatus : Nat := 409

/-- A sync request. -/
structure Request where
  epoch : Nat
  /-- The tab's id and its secret. -/
  id : Nat
  secret : Nat
  /-- The tab has the first `start` log entries. -/
  start : Nat
  /-- The sequence number of the first message it carries. -/
  firstSeq : Nat
  /-- Pending messages of the tab, oldest first. -/
  msgs : List String
  deriving BEq

/-- The ops a request submits: its messages, numbered from `firstSeq`, all under its own id. -/
def Request.ops (q : Request) : List (Op String) :=
  q.msgs.zipIdx.map fun (m, k) => { client := q.id, seq := q.firstSeq + k, msg := m }

/-- The bytes of messages together (as UTF-8, before escaping). -/
def bytes (ms : List String) : Nat := (ms.map (·.utf8ByteSize)).sum

/-- The longest prefix of `ms` with at most `n` messages and at most `budget` bytes. -/
def fitting : Nat → Nat → List String → List String
  | n + 1, budget, m :: rest => if m.utf8ByteSize ≤ budget then m :: fitting n (budget - m.utf8ByteSize) rest else []
  | _, _, _ => []

/-- The request a tab makes: where it is, and its oldest pending messages, as many as fit in
`maxMsgs` and `maxMsgBytes`. So a tab that was offline for long catches up over several round
trips instead of sending one body the server refuses. A prefix, never a selection: the messages
are numbered from `firstSeq`. -/
def request {σ : Type} (epoch secret : Nat) (c : Client σ String) : Request :=
  { epoch, id := c.id, secret, start := c.seen, firstSeq := c.acked, msgs := fitting maxMsgs maxMsgBytes c.pending }

def encodeRequest (q : Request) : String :=
  encodeRows ([toString q.epoch, toString q.id, toString q.secret, toString q.start, toString q.firstSeq]
    :: q.msgs.map fun m => [escape m])

/-- A row that holds one message. -/
def decodeMsg : List String → Option String
  | [m] => some (unescape m)
  | _ => none

/-- `none` if the head row is not five numbers or any other row is not one field: a request is
read whole or not at all. -/
def decodeRequest (body : String) : Option Request :=
  match decodeRows body with
  | [e, i, s, a, f] :: rows => do
    let epoch ← e.toNat?
    let id ← i.toNat?
    let secret ← s.toNat?
    let start ← a.toNat?
    let firstSeq ← f.toNat?
    let msgs ← rows.mapM decodeMsg
    some { epoch, id, secret, start, firstSeq, msgs }
  | _ => none

/-! ## Sync: the reply -/

/-- A sync reply: log entries from index `start`, under `epoch`. -/
structure Reply where
  epoch : Nat
  start : Nat
  /-- The log goes on beyond the last entry of this reply. -/
  more : Bool
  entries : List (Nat × String)
  deriving BEq

def encodeReply (r : Reply) : String :=
  encodeRows ([toString r.epoch, toString r.start, if r.more then "1" else "0"]
    :: r.entries.map fun e => [toString e.1, escape e.2])

/-- The field `more`: `1` or `0`, and no other text. -/
def decodeMore (f : String) : Option Bool :=
  if f = "1" then some true else if f = "0" then some false else none

/-- A row that holds one log entry. -/
def decodeEntry : List String → Option (Nat × String)
  | [who, m] => who.toNat?.map fun who => (who, unescape m)
  | _ => none

/-- `none` if the first row is not two numbers and `more`, or any other row is malformed: a
reply is applied whole or not at all. -/
def decodeReply (body : String) : Option Reply :=
  match decodeRows body with
  | [e, s, m] :: rows => do
    let epoch ← e.toNat?
    let start ← s.toNat?
    let more ← decodeMore m
    let entries ← rows.mapM decodeEntry
    some { epoch, start, more, entries }
  | _ => none

end LeanUI.Sync.Proto
