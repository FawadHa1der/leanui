module
public import LeanUI
public import LeanUI.Sync
public import LeanUI.Sync.App
meta import LeanUI.Syntax
/-!
# Together (spike): a sign-up sheet several visitors share

Shifts with a fixed number of seats; a visitor types a name and takes or leaves a seat. The state
is shared by replay (`LeanUI.Sync`): the server orders the messages, every tab replays the log and
shows its own unconfirmed messages on top.

The shared logic is the pure function `Seats.step`, with no effects. `examples/TogetherProofs.lean`
proves that after *every* list of messages no shift is over capacity and nobody holds two seats,
and `LeanUI.Sync.Sys.screen_inv` carries that to every screen at every moment.

What stays local to a tab: the name field (`Local`). The round trips, the offline switch and the
counters are `LeanUI.Sync.Shared.program`'s: this file has no networking in it.
-/
@[expose] public section
open LeanUI Attr

namespace Together

/-! ## The shared machine -/
namespace Seats

/-- The shifts: label and number of seats. -/
def shifts : List (String × Nat) :=
  [("Door, 18:00", 1), ("Bar, 18:00", 2), ("Bar, 21:00", 2), ("Clean-up, 23:00", 3)]

def cap (k : Nat) : Nat := (shifts[k]?.map (·.2)).getD 0

/-- Who holds a seat: (shift, name), in the order the seats were taken. -/
structure State where
  seats : List (Nat × String) := []

inductive Msg where
  | take (shift : Nat) (who : String)
  | leave (shift : Nat) (who : String)

def taken (k : Nat) (s : State) : List (Nat × String) := s.seats.filter (·.1 == k)

def step : Msg → State → State
  | .take k who, s =>
    if (taken k s).length < cap k && !(s.seats.map (·.2)).contains who then { seats := s.seats ++ [(k, who)] } else s
  | .leave k who, s => { seats := s.seats.filter fun p => !(p.1 == k && p.2 == who) }

def machine : Sync.Machine State Msg := { init := {}, step }

/-- One message per line of the log: `t <shift> <name>` or `l <shift> <name>`. -/
def enc : Msg → String
  | .take k who => s!"t {k} {who.replace "\n" " "}"
  | .leave k who => s!"l {k} {who.replace "\n" " "}"

def dec (s : String) : Option Msg :=
  match s.splitOn " " with
  | tag :: k :: rest =>
    match k.toNat? with
    | some k =>
      let who := " ".intercalate rest
      if tag == "t" then some (.take k who) else if tag == "l" then some (.leave k who) else none
    | none => none
  | _ => none

def codec : Sync.Codec Msg := { enc, dec }

/-- What every tab runs: the machine over the strings in the log. -/
def wire : Sync.Machine State String := machine.wire codec

/-- The state as text (the tests compare what a browser shows with the server's native replay). -/
def State.render (s : State) : String :=
  "; ".intercalate <| (List.range shifts.length).map fun k =>
    s!"{k}: " ++ ", ".intercalate ((taken k s).map (·.2))

end Seats

/-! ## The page -/

/-- What stays in the tab: the name typed. -/
abbrev Local := String

inductive Ui where
  | name (s : String)
  | take (k : Nat)
  | leave (k : Nat)

abbrev Msg := Sync.Msg Ui

def me (name : Local) : String := name.trimAscii.toString

/-- A UI message: the name field is local; taking and leaving a seat are shared messages. -/
def uiUpdate : Ui → Local → Seats.State → Local × List Seats.Msg
  | .name s, _, _ => (s, [])
  | .take k, n, _ => (n, if (me n).isEmpty then [] else [.take k (me n)])
  | .leave k, n, _ => (n, if (me n).isEmpty then [] else [.leave k (me n)])

def shiftRow (name : Local) (st : Sync.Status) (s : Seats.State) (k : Nat) (label : String) (cap : Nat) : Html Msg :=
  let names := (Seats.taken k s).map (·.2)
  let mine := names.contains (me name)
  let full := names.length ≥ cap
  let has := (s.seats.map (·.2)).contains (me name);
  <tr class:over={names.length > cap}>
    <th>{label}</th>
    <td class="cap">{names.length}/{cap}</td>
    <td class="names" id={s!"names-{k}"}>{", ".intercalate names}</td>
    <td>
      {if mine then <button id={s!"leave-{k}"} onClick={.ui (.leave k)}>Leave</button>
       else <button id={s!"take-{k}"} disabled={full || has || st.id.isNone || (me name).isEmpty} onClick={.ui (.take k)}>Take a seat</button>}
    </td>
  </tr>

def view (name : Local) (s : Seats.State) (st : Sync.Status) : Html Msg :=
  <main class="together">
    <h1>Who does which shift?</h1>
    <p class="lead">Open this page in two windows. Each shift has a fixed number of seats and a person holds at most one.</p>
    <p class="me">
      <label>Your name{" "}<input id="name" value={name} onInput={fun v => .ui (.name v)} placeholder="type a name" /></label>
      {" "}
      <label class="switch"><input id="online" type="checkbox" checked={st.online} onCheck={.online} />{" "}online</label>
    </p>
    <table class="shifts"><tbody>
      {...(Seats.shifts.zipIdx.map fun ((label, cap), k) => shiftRow name st s k label cap).toArray}
    </tbody></table>
    <p id="state" class="state">{Seats.State.render s}</p>
    <p id="status" class="status">
      {if st.lost then "The server restarted and its log is gone: reload."
       else match st.id with
         | none => "joining…"
         | some i => s!"tab #{i}{if st.long then " (long poll)" else ""}"}
      {" · "}confirmed: <span id="seen">{st.seen}</span>
      {" · "}pending: <span id="pending">{st.pending}</span>
      {" · "}round trips: <span id="syncs">{st.syncs}</span>
      {" · "}replays: <span id="replays">{st.replays}</span>
      {" · "}failed requests: <span id="errors">{st.errors}</span>
    </p>
  </main>

def app : Sync.Shared Seats.State Seats.Msg Local Ui :=
  { machine := Seats.machine, codec := Seats.codec, initLocal := fun _ => "", update := uiUpdate, view }

def program : Program (Sync.Model Seats.State Local) Msg := app.program

end Together
