module
public import LeanUI.Sync
/-!
# Shared state by replay: the text format of the round trips

A tab talks to the sequencer in two requests. Both sides use this module, so there is one place
that knows the format.

* `join`: the reply is `<id> <epoch>` (`Join`): the tab's id, and the epoch of the log.
* `sync`: one request does both directions, "my pending messages; the log from where I am".
  The request body (`Request`) is `<client> <start> <firstSeq> <epoch>` and then one pending
  message per line; the message on line `k` is the op with sequence number `firstSeq + k`.
  The reply body (`Reply`) is `<epoch> <start>` and then one line `<client> <seq> <message>` per
  log entry, from index `start`.

`epoch` names one life of the log. A sequencer that lost its log answers under a new epoch and
refuses requests made for the old one, so a tab of the old log cannot put ops into the new one.

Nothing in this module is proved; `tests/Sync.lean` exercises it. What a wrong decoder could
break is delivery and agreement between tabs. It could not make a tab show a state that breaks an
app's rule: `LeanUI.Proofs.SyncApp` holds for every reply body.

**Limits of this format.** A message is an opaque string *without line breaks*: a message that
contained one would be read back as two entries, so a codec used with this format must not
produce line breaks. Numbers are read with `String.toNat?`, which is lenient: `07` and `1_0` are
numbers too.
-/
@[expose] public section
namespace LeanUI.Sync.Proto

/-! ## Join -/

/-- The reply to `join`. -/
structure Join where
  /-- The tab's id. -/
  id : Nat
  /-- The epoch of the log the tab joined. -/
  epoch : Nat

def encodeJoin (j : Join) : String := s!"{j.id} {j.epoch}"

def decodeJoin (body : String) : Option Join :=
  match body.splitOn " " with
  | [i, e] => do
    let id ← i.toNat?
    let epoch ← e.toNat?
    some { id, epoch }
  | _ => none

/-! ## Sync: the request -/

/-- How many bytes of pending messages one request carries at most (more only when its first
message alone is longer). -/
def maxRequestBytes : Nat := 32000

/-- The longest prefix of `ms` that fits in `budget` bytes (one more per message, for its line
break). It collects into `acc`: a recursion as deep as the prefix is long would exhaust the stack
of a browser tab on a long queue of short messages. -/
def within (budget : Nat) (ms : List String) (acc : Array String := #[]) : List String :=
  match ms with
  | [] => acc.toList
  | m :: rest =>
    if m.utf8ByteSize + 1 ≤ budget then within (budget - (m.utf8ByteSize + 1)) rest (acc.push m) else acc.toList

/-- A request carries the oldest pending messages only: the first one always, then as many as fit
with it in `maxRequestBytes`. So a tab that was offline for long catches up over several round
trips instead of sending one body the server refuses. A prefix, never a selection: the server
numbers the messages from `firstSeq`. -/
def encodeRequest {σ : Type} (epoch : Nat) (c : Client σ String) : String :=
  let ms := match c.pending with
    | [] => []
    | m :: rest => m :: within (maxRequestBytes - (m.utf8ByteSize + 1)) rest
  "\n".intercalate (s!"{c.id} {c.seen} {c.acked} {epoch}" :: ms)

/-- A sync request as the sequencer reads it. -/
structure Request where
  client : Nat
  /-- The tab has the first `start` log entries. -/
  start : Nat
  epoch : Nat
  /-- The pending messages it carries, as ops under `client`. -/
  ops : List (Op String)

def decodeRequest (body : String) : Option Request :=
  match body.splitOn "\n" with
  | head :: rest =>
    match head.splitOn " " with
    | [c, s, a, e] => do
      let client ← c.toNat?
      let start ← s.toNat?
      let firstSeq ← a.toNat?
      let epoch ← e.toNat?
      some { client, start, epoch, ops := rest.zipIdx.map fun (m, k) => { client, seq := firstSeq + k, msg := m } }
    | _ => none
  | [] => none

/-! ## Sync: the reply -/

def encodeOp (op : Op String) : String := s!"{op.client} {op.seq} {op.msg}"

def decodeOp (line : String) : Option (Op String) :=
  match line.splitOn " " with
  | c :: s :: rest => do
    let client ← c.toNat?
    let seq ← s.toNat?
    some { client, seq, msg := " ".intercalate rest }
  | _ => none

/-- Log entries from index `start`, under `epoch`. -/
def encodeReply (epoch start : Nat) (ops : List (Op String)) : String :=
  "\n".intercalate (s!"{epoch} {start}" :: ops.map encodeOp)

/-- A sync reply as the tab reads it. -/
structure Reply where
  epoch : Nat
  start : Nat
  ops : List (Op String)

/-- `none` if any line is malformed: a reply is applied whole or not at all. -/
def decodeReply (body : String) : Option Reply :=
  match body.splitOn "\n" with
  | head :: rest =>
    match head.splitOn " " with
    | [e, s] => do
      let epoch ← e.toNat?
      let start ← s.toNat?
      let ops ← rest.mapM decodeOp
      some { epoch, start, ops }
    | _ => none
  | [] => none

end LeanUI.Sync.Proto
