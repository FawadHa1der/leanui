module
/-!
# Shared state by replay (spike)

Several visitors share one state without a CRDT: a single writer (the sequencer) orders messages
into one append-only log; every client replays the log and keeps its own unconfirmed messages on
top (the optimistic view). Everything is generic in the machine (`init`, `step`): the pure half of a
LeanUI `Program`. `Init` only, so it compiles to wasm and natively from the same source.

* `Server` is the sequencer. It does **not** run the machine: it orders opaque messages and accepts
  an op only if its sequence number is the next one for its client. So one server serves any app.
* `Client` is one browser tab: the replay of the log prefix it has seen, plus its pending messages.
* `Machine.wire` turns a machine over typed messages into one over strings (what the log holds):
  a string that does not decode is a no-op. Clients run this machine, so what a tab shows for its
  own pending message is by construction what everyone else will compute from the same string.

`LeanUI.Proofs.Sync` proves the properties; `Proto` below is the (unproved, tested) text format.
-/
@[expose] public section
namespace LeanUI.Sync

structure Machine (σ μ : Type) where
  init : σ
  step : μ → σ → σ

variable {σ μ : Type}

def Machine.run (M : Machine σ μ) (s : σ) (ms : List μ) : σ := ms.foldl (fun s m => M.step m s) s

/-- A message as a client submits it: who sent it and the sender's own sequence number. -/
structure Op (μ : Type) where
  client : Nat
  seq : Nat
  msg : μ

def msgs (l : List (Op μ)) : List μ := l.map (·.msg)
/-- Client `i`'s entries in a log. -/
def ownOps (i : Nat) (l : List (Op μ)) : List (Op μ) := l.filter (·.client = i)
def countOwn (i : Nat) (l : List (Op μ)) : Nat := (ownOps i l).length

/-! ## The sequencer -/

structure Server (μ : Type) where
  log : List (Op μ) := []

/-- A submission arrives (a retry, a duplicate, out of order, from the future): it is appended
only if it is the next op of its client. -/
def Server.submit (sv : Server μ) (op : Op μ) : Server μ :=
  if op.seq = countOwn op.client sv.log then { log := sv.log ++ [op] } else sv

/-- Entries `start, …, start+n-1` of the log: the reply to a poll. -/
def Server.slice (sv : Server μ) (start n : Nat) : List (Op μ) := (sv.log.drop start).take n

/-! ## The client -/

structure Client (σ μ : Type) where
  id : Nat
  /-- The replay of the first `seen` log entries. -/
  confirmed : σ
  seen : Nat := 0
  /-- How many of this client's own ops are among those entries. -/
  acked : Nat := 0
  /-- This client's messages that are not confirmed yet, oldest first; the first has sequence
  number `acked`. -/
  pending : List μ := []

def Client.new (M : Machine σ μ) (id : Nat) : Client σ μ := { id, confirmed := M.init }

/-- What the user sees: the confirmed state with the pending messages on top. -/
def Client.view (M : Machine σ μ) (c : Client σ μ) : σ := M.run c.confirmed c.pending

/-- The user does something: it shows at once, and the op goes to the server. -/
def Client.act (c : Client σ μ) (m : μ) : Client σ μ × Op μ :=
  ({ c with pending := c.pending ++ [m] }, { client := c.id, seq := c.acked + c.pending.length, msg := m })

/-- The ops a client (re)sends: all its pending messages, numbered from `acked`. -/
def Client.outbox (c : Client σ μ) : List (Op μ) :=
  c.pending.zipIdx.map fun (m, k) => { client := c.id, seq := c.acked + k, msg := m }

/-- A reply to a poll arrives: the log entries from index `start`. Replies may be stale, may
overlap what the client has, and may arrive twice; a reply that leaves a gap is ignored. -/
def Client.receive (M : Machine σ μ) (c : Client σ μ) (start : Nat) (ops : List (Op μ)) : Client σ μ :=
  if start ≤ c.seen then
    let fresh := ops.drop (c.seen - start)
    let own := countOwn c.id fresh
    { c with confirmed := M.run c.confirmed (msgs fresh), seen := c.seen + fresh.length,
             acked := c.acked + own, pending := c.pending.drop own }
  else c

/-! ## Typed messages over a log of strings -/

structure Codec (μ : Type) where
  enc : μ → String
  dec : String → Option μ

/-- The machine clients actually run: over the strings in the log. A string that does not decode
changes nothing. -/
def Machine.wire (M : Machine σ μ) (C : Codec μ) : Machine σ String :=
  { init := M.init, step := fun s x => match C.dec s with
      | some m => M.step m x
      | none => x }

/-! ## The text protocol (one round trip: "here are my pending ops; give me the log from `seen`")

Request body: `<client> <start> <firstSeq> <epoch>` then one pending message per line.
Reply body: `<epoch> <start>` then one line `<client> <seq> <message>` per log entry.
Messages are opaque strings without newlines. `epoch` names one life of the log: a server that
lost its log answers under a new epoch and refuses requests made for the old one, so a tab of the
old log can never put ops into the new one. Not proved; exercised by the tests. -/
namespace Proto

/-- The longest prefix of `ms` that fits in `budget` bytes (one more per message, for its newline). -/
def within : Nat → List String → List String
  | _, [] => []
  | budget, m :: rest =>
    if m.utf8ByteSize + 1 ≤ budget then m :: within (budget - (m.utf8ByteSize + 1)) rest else []

/-- A request carries the oldest pending messages only, as many as fit in about 32 kB (always at
least one): a tab that was offline for long catches up over several round trips instead of
sending one body the server refuses. A prefix, never a selection: the server numbers them from
`acked`. -/
def encodeRequest (epoch : Nat) (c : Client σ String) : String :=
  let ops := match c.pending with
    | [] => []
    | m :: rest => m :: within 32000 rest
  "\n".intercalate (s!"{c.id} {c.seen} {c.acked} {epoch}" :: ops)

structure Request where
  client : Nat
  start : Nat
  epoch : Nat
  ops : List (Op String)

def decodeRequest (body : String) : Option Request :=
  match body.splitOn "\n" with
  | head :: rest =>
    match head.splitOn " " with
    | [c, s, a, e] => do
      let c ← c.toNat?
      let s ← s.toNat?
      let a ← a.toNat?
      let e ← e.toNat?
      some { client := c, start := s, epoch := e, ops := rest.zipIdx.map fun (m, k) => { client := c, seq := a + k, msg := m } }
    | _ => none
  | [] => none

def encodeOp (o : Op String) : String := s!"{o.client} {o.seq} {o.msg}"

def decodeOp (line : String) : Option (Op String) :=
  match line.splitOn " " with
  | c :: s :: rest => do
    let c ← c.toNat?
    let s ← s.toNat?
    some { client := c, seq := s, msg := " ".intercalate rest }
  | _ => none

def encodeReply (epoch start : Nat) (ops : List (Op String)) : String :=
  "\n".intercalate (s!"{epoch} {start}" :: ops.map encodeOp)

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
      let e ← e.toNat?
      let s ← s.toNat?
      let ops ← rest.mapM decodeOp
      some { epoch := e, start := s, ops }
    | _ => none
  | [] => none

end Proto

end LeanUI.Sync
