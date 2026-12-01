module
/-!
# Shared state by replay

Several visitors share one state, with no merge logic. A single writer, the sequencer, puts
messages into one ordered, append-only log. Every tab replays that log with the same step function
and keeps its own unconfirmed messages on top (the optimistic view). A multi-user interleaving is
then just a list of (sender, message) entries, so what an app has proved for every such list
carries over to what a tab shows. The proof modules named below say exactly how, and under which
assumptions; `docs/SYNC.md` has the whole picture.

```
 tab A                                sequencer                       tab B
 confirmed = replay of log[0, seen)   log = [(sender, message), ...]  confirmed = replay of log[0, seen')
 view      = confirmed + pending      appends a message only if it    view      = confirmed + pending
                                      is the next one of its sender;
                                      does not run the app
        --- my pending ops; the log from `seen` --->
        <------------- a slice of the log ----------
```

Everything here is generic in the `Machine`, the shared and pure half of an app:

* `Machine`: an initial state and `step sender message state`. The step is told who sent each
  message (the id recorded with the log entry) and returns no command, so replaying a log never
  repeats an effect.
* `Op`: a message as a tab submits it: the sender's id, the sender's own sequence number, the
  message.
* `Server`: the sequencer as a model. Its log is a list of (sender, message) entries, which is
  exactly what a machine runs over. It does not run the machine. It orders opaque messages and
  appends an op's message only if the op is the next one of its sender, so a retry, a duplicate
  or an op that arrives early changes nothing, and one sequencer serves any app.
  `LeanUI.Sync.Sequencer` is the same sequencer with an array and a hash map, for a server to run.
* `Client`: one tab: the replay of the log prefix it has received, and its pending messages.
* `Codec`, `Machine.wire`: a machine over typed messages as a machine over strings, which is what
  a log on the wire holds. A string that does not decode changes nothing.

`LeanUI.Proofs.Sync` proves what these definitions guarantee, for every machine and every schedule
of a model of the whole system: user actions, deliveries and replies in any order, and ops from
tabs that misbehave under their own id. Its header says what that model assumes.
`LeanUI.Sync.App` turns a shared app into an ordinary `Program`, and `LeanUI.Proofs.SyncApp`
proves what that program shows whatever the network does.

The rest is the round trips. `LeanUI.Sync.Proto` is their text format, `LeanUI.Sync.Room` is
everything a server decides about a request (who a tab is, epochs, limits) as pure functions, and
`LeanUI.Server.Sync` is the HTTP route around those.

This module imports nothing (`Init` only). The definitions are small and over lists, because the
proofs are about exactly these definitions. Tabs run `Machine` and `Client` as defined here.
`Server` and `Client.outbox` are the specification: nothing runs them, and what does run in their
place (`Sequencer` on a server, `Proto.request` in a tab) is proved against them.
-/
@[expose] public section
namespace LeanUI.Sync

/-- The shared half of an app: the state every tab computes by replay, and its step.

`step` returns no command: it has no effects, so a tab may replay the same message any number of
times. Every tab must compute the same state from the same log, so keep `σ` and `step` to `Nat`,
`Int`, `String`, `List` and the like; `Float` results can differ between the native and the wasm
build. -/
structure Machine (σ μ : Type) where
  init : σ
  /-- `step who m s`: the state after the tab with id `who` sent `m` in state `s`. -/
  step : Nat → μ → σ → σ

variable {σ μ : Type}

/-- Replay: run the machine over (sender, message) entries, oldest first. -/
def Machine.run (M : Machine σ μ) (s : σ) (es : List (Nat × μ)) : σ :=
  es.foldl (fun s e => M.step e.1 e.2 s) s

/-- A message as a tab submits it. -/
structure Op (μ : Type) where
  /-- The sender's id. -/
  client : Nat
  /-- The sender's own sequence number: 0 for its first message, 1 for the next, and so on. -/
  seq : Nat
  msg : μ
  deriving BEq, Inhabited

/-- Client `i`'s entries in a log: the ones recorded with sender `i`. -/
def ownEntries (i : Nat) (l : List (Nat × μ)) : List (Nat × μ) := l.filter (·.1 = i)

/-- How many entries of a log are client `i`'s. -/
def countOwn (i : Nat) (l : List (Nat × μ)) : Nat := (ownEntries i l).length

/-! ## The sequencer (model) -/

/-- The sequencer: the log, oldest entry first. An entry is a message with the id of its sender. -/
structure Server (μ : Type) where
  log : List (Nat × μ) := []

/-- A submission arrives. Its message is appended, with its sender's id, only if the op is the
next one of its sender: a retry or a duplicate (a sequence number the log already has) and an op
that arrives before its predecessors (a sequence number from the future) leave the log as it
is. -/
def Server.submit (sv : Server μ) (op : Op μ) : Server μ :=
  if op.seq = countOwn op.client sv.log then { log := sv.log ++ [(op.client, op.msg)] } else sv

/-- Entries `start, …, start + n - 1` of the log (fewer at its end): the reply to a tab that has
the first `start` entries. -/
def Server.slice (sv : Server μ) (start n : Nat) : List (Nat × μ) := (sv.log.drop start).take n

/-! ## The client -/

/-- One tab. -/
structure Client (σ μ : Type) where
  id : Nat
  /-- The replay of the first `seen` log entries. -/
  confirmed : σ
  /-- How many log entries this tab has received. -/
  seen : Nat := 0
  /-- How many of those entries are this tab's own. -/
  acked : Nat := 0
  /-- This tab's messages that are not confirmed yet, oldest first. The first one has sequence
  number `acked`. -/
  pending : List μ := []

/-- A tab that has received nothing and done nothing. -/
def Client.new (M : Machine σ μ) (id : Nat) : Client σ μ := { id, confirmed := M.init }

/-- What the tab shows: the confirmed state with its own pending messages on top, each one sent
by this tab. -/
def Client.view (M : Machine σ μ) (c : Client σ μ) : σ :=
  M.run c.confirmed (c.pending.map fun m => (c.id, m))

/-- The user does something: it shows at once (`view`), and stays pending until the log confirms
it. -/
def Client.act (c : Client σ μ) (m : μ) : Client σ μ := { c with pending := c.pending ++ [m] }

/-- The ops a tab has to get to the sequencer: all its pending messages, numbered from `acked`.
It may send them, or any of them, as often as it likes (`Server.submit`). -/
def Client.outbox (c : Client σ μ) : List (Op μ) :=
  c.pending.zipIdx.map fun (m, k) => { client := c.id, seq := c.acked + k, msg := m }

/-- A reply arrives: the log entries from index `start`. A reply may be stale, may overlap what
the tab has and may arrive twice: only the entries past `seen` are used. A reply that would leave
a gap (`start > seen`) is ignored. The tab's own entries among the new ones confirm that many of
its oldest pending messages. -/
def Client.receive (M : Machine σ μ) (c : Client σ μ) (start : Nat) (es : List (Nat × μ)) : Client σ μ :=
  if start ≤ c.seen then
    let fresh := es.drop (c.seen - start)
    let own := countOwn c.id fresh
    { c with confirmed := M.run c.confirmed fresh, seen := c.seen + fresh.length,
             acked := c.acked + own, pending := c.pending.drop own }
  else c

/-! ## Typed messages over a log of strings -/

/-- How an app's shared messages are written into the log and read back. -/
structure Codec (μ : Type) where
  enc : μ → String
  dec : String → Option μ

/-- The machine tabs actually run: over the strings in the log. A string that does not decode
changes nothing, whoever sent it. A tab runs this machine for its own pending messages too: the
same step, on the same string, that every tab runs when the entry comes back in the log. -/
def Machine.wire (M : Machine σ μ) (C : Codec μ) : Machine σ String where
  init := M.init
  step who x s := match C.dec x with
    | some m => M.step who m s
    | none => s

end LeanUI.Sync
