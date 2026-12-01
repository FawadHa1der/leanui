module
public import Std.Data.HashMap
public import LeanUI.Sync
/-!
# The sequencer as a server runs it

`LeanUI.Sync.Server` is the model: its log is a list, and each submission recounts the sender's
entries. `Sequencer` is the same sequencer with the log in an array and each client's next
sequence number in a hash map, so a submission costs one lookup and one push however long the log
is (as long as nothing else holds the array: a server that keeps it in a shared reference pays
one copy of the array per request that appends).

`LeanUI.Proofs.SyncSequencer` proves that it does what the model does (`Sequencer.log_eq`,
`Sequencer.slice_eq`), so what is proved about the model's log holds for this one's. A server
imports this module; it needs no proof module to run.
-/
@[expose] public section
namespace LeanUI.Sync

variable {μ : Type}

/-- The sequencer: the log, oldest entry first, and a table of sequence numbers. -/
structure Sequencer (μ : Type) where
  log : Array (Nat × μ) := #[]
  /-- For every client with an entry in the log: how many it has, which is the sequence number
  its next op must carry. -/
  next : Std.HashMap Nat Nat := {}

/-- A submission arrives: its message is appended, with its sender's id, only if the op is the
next one of its sender (`Server.submit`). -/
def Sequencer.submit (q : Sequencer μ) (op : Op μ) : Sequencer μ :=
  if op.seq = q.next.getD op.client 0 then
    { log := q.log.push (op.client, op.msg), next := q.next.insert op.client (op.seq + 1) }
  else q

/-- Entries `start, …, start + n - 1` of the log, fewer at its end (`Server.slice`). -/
def Sequencer.slice (q : Sequencer μ) (start n : Nat) : List (Nat × μ) :=
  (q.log.extract start (start + n)).toList

end LeanUI.Sync
