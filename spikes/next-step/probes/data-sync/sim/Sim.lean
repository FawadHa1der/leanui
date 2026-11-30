import Replay
/-!
Probe: a deterministic simulation of the whole system (server + 3 clients + a hostile network)
using the very functions the theorems are about. It checks convergence at quiescence (which the
theorems promise) and measures what they do NOT promise: whether a pending message still means
what the user meant after the log is replayed under it ("intent"), for two id schemes.
-/
open Probe.Replay

structure Todo where
  id : Nat
  title : String
  done : Bool
  deriving BEq, Repr, Inhabited

structure S where
  todos : List Todo := []
  next : Nat := 1
  deriving BEq, Repr

inductive Msg where
  /-- `id = 0`: the machine allocates the id (`next`); else the client chose it. -/
  | add (id : Nat) (title : String)
  /-- `expect` is a ghost for the measurement: the title the user saw at that id. -/
  | toggle (id : Nat) (expect : String)
  | remove (id : Nat) (expect : String)
  deriving Inhabited

instance : Inhabited (Client S Msg) := ⟨{ id := 0, confirmed := {} }⟩

def step : Msg → S → S
  | .add 0 t, s => { todos := s.todos ++ [⟨s.next, t, false⟩], next := s.next + 1 }
  | .add i t, s => if s.todos.any (·.id == i) then s else { s with todos := s.todos ++ [⟨i, t, false⟩] }
  | .toggle i _, s => { s with todos := s.todos.map fun t => if t.id == i then { t with done := !t.done } else t }
  | .remove i _, s => { s with todos := s.todos.filter (·.id != i) }

def M : Machine S Msg := { init := {}, step }

structure Rng where s : UInt64
def Rng.next (r : Rng) : Rng × Nat :=
  let s := r.s * 6364136223846793005 + 1442695040888963407
  (⟨s⟩, (s >>> 33).toNat)
def Rng.below (r : Rng) (n : Nat) : Rng × Nat := let (r, x) := r.next; (r, x % (max n 1))

structure World where
  sv : Server S Msg := Server.new M
  cs : Array (Client S Msg)
  made : Array Nat            -- per client: how many todos it created (for namespaced ids)
  rng : Rng
  accepted : Nat := 0
  rejected : Nat := 0         -- submissions the server ignored (duplicates, out of order)
  wrongTarget : Nat := 0      -- toggle/remove applied to a todo with another title
  goneTarget : Nat := 0       -- toggle/remove whose todo no longer exists (someone removed it)
  targeted : Nat := 0
  stalePolls : Nat := 0

def World.act (w : World) (i : Nat) (namespaced : Bool) : World := Id.run do
  let c := w.cs[i]!
  let v := c.view M
  let (rng, k) := w.rng.below 10
  let mut w := { w with rng }
  -- keep the list near 30 todos so a run stays fast: add less and remove more when it is long
  let long := v.todos.length ≥ 30
  let msg ← if (k < (if long then 2 else 5)) || v.todos.isEmpty then do
      let n := w.made[i]!
      w := { w with made := w.made.set! i (n + 1) }
      pure (Msg.add (if namespaced then (i + 1) * 1000000 + n else 0) s!"c{i}-t{n}")
    else do
      let (rng, j) := w.rng.below v.todos.length
      w := { w with rng }
      let t := v.todos[j]!
      pure (if k < (if long then 5 else 8) then Msg.toggle t.id t.title else Msg.remove t.id t.title)
  let (c', _) := c.act msg
  return { w with cs := w.cs.set! i c' }

/-- The network hands the server one of client `i`'s unconfirmed ops: usually the oldest, sometimes
a later one (reordering) or one already applied (a retry). -/
def World.deliver (w : World) (i : Nat) : World := Id.run do
  let c := w.cs[i]!
  -- the client's ops not yet seen by it: seq = c.acked + j
  if c.pending.isEmpty then return w
  let (rng, r) := w.rng.below 10
  let (rng, j) := if r < 7 then (rng, 0) else rng.below c.pending.length
  let op : Op Msg := { client := i, seq := c.acked + j, msg := c.pending[j]! }
  let w := { w with rng }
  if op.seq = w.sv.next i then
    -- measure intent before applying
    let (tg, wrong, gone) := match op.msg with
      | .toggle id e | .remove id e =>
        match w.sv.state.todos.find? (·.id == id) with
        | some t => (1, if t.title == e then 0 else 1, 0)
        | none => (1, 0, 1)
      | _ => (0, 0, 0)
    return { w with sv := w.sv.submit M op, accepted := w.accepted + 1, targeted := w.targeted + tg,
                    wrongTarget := w.wrongTarget + wrong, goneTarget := w.goneTarget + gone }
  else
    return { w with sv := w.sv.submit M op, rejected := w.rejected + 1 }

/-- A poll reply reaches client `i`: a slice of the log that may start before what it has. -/
def World.poll (w : World) (i : Nat) (full : Bool := false) : World := Id.run do
  let c := w.cs[i]!
  if full then
    return { w with cs := w.cs.set! i (c.receive M c.seen (w.sv.log.drop c.seen)) }
  let (rng, back) := w.rng.below 4
  let «from» := c.seen - (if back == 0 then min c.seen 3 else 0)
  let (rng, n) := rng.below 6
  let c' := c.receive M «from» ((w.sv.log.drop «from»).take n)
  return { w with rng, cs := w.cs.set! i c', stalePolls := w.stalePolls + (if «from» < c.seen then 1 else 0) }

def World.quiesce (w : World) : World := Id.run do
  let mut w := w
  for i in [0:w.cs.size] do
    -- deliver the oldest pending op until none is left unaccepted, then read the whole log
    for _ in [0:100000] do
      let c := w.cs[i]!
      let sentUpTo := c.acked + c.pending.length
      if w.sv.next i ≥ sentUpTo then break
      let j := w.sv.next i - c.acked
      w := { w with sv := w.sv.submit M { client := i, seq := c.acked + j, msg := c.pending[j]! } }
  for i in [0:w.cs.size] do w := w.poll i (full := true)
  return w

def run (seed : UInt64) (steps : Nat) (namespaced : Bool) : IO Unit := do
  let n := 3
  let mut w : World := { cs := (Array.range n).map (Client.new M ·), made := Array.replicate n 0, rng := ⟨seed⟩ }
  let mut convChecks := 0
  let mut convFails := 0
  for t in [0:steps] do
    let (rng, i) := w.rng.below n
    let (rng, k) := rng.below 10
    w := { w with rng }
    w := if k < 3 then w.act i namespaced else if k < 7 then w.deliver i else w.poll i
    if (t + 1) % 500 == 0 then
      w := w.quiesce
      convChecks := convChecks + 1
      unless w.cs.all (fun c => c.pending.isEmpty && c.view M == w.sv.state) do convFails := convFails + 1
  IO.println s!"seed {seed} ids={if namespaced then "client-chosen" else "server-counter"}: {steps} events, log {w.sv.log.length}, accepted {w.accepted}, ignored submissions {w.rejected}, stale polls {w.stalePolls}; convergence checks {convChecks}, failures {convFails}; targeted ops {w.targeted}: wrong target {w.wrongTarget}, target gone {w.goneTarget}"

def main : IO Unit := do
  for seed in [1, 2, 3] do
    run seed 30000 false
    run seed 30000 true
