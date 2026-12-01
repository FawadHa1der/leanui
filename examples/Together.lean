module
public import LeanUI
public import LeanUI.Sync.App
meta import LeanUI.Syntax
/-!
# Together: a sign-up sheet several visitors share

A few shifts, each with a fixed number of seats. A visitor takes one seat, or leaves theirs, or
clears the whole sheet. The sheet is shared by replay (`LeanUI.Sync`): a sequencer orders the
messages, every tab replays the log and shows its own unconfirmed messages on top.

A visitor is the id the sequencer gave their tab ("Visitor 3"); there is no name to type. The
shared step is told who sent each message, so a take or a leave moves a seat only for its own
sender. A visitor is a tab, not a person: someone who opens the page twice, or reloads it, is two
visitors, and nobody can leave the seat of a tab that is gone. That is what `clear` is for: any
visitor may empty the sheet, for everybody. (The sheet also starts empty when the server
restarts, or when the room reaches one of its limits: `LeanUI.Sync.Room`.)

The shared logic is the pure function `Seats.step`. `examples/TogetherProofs.lean` proves that
after every list of (sender, message) entries no shift has more people than seats and nobody
holds two seats, and that this holds for what `Together.program` shows after every list of its
messages.

The round trips belong to `LeanUI.Sync.Shared.program`: this file has no networking in it. The
view is the least that makes a complete program; the page for the site is not part of this file.
-/
@[expose] public section
open LeanUI Attr

namespace Together

/-! ## The shared machine -/
namespace Seats

/-- The shifts: label and number of seats. -/
def shifts : List (String × Nat) :=
  [("Door, 18:00", 1), ("Bar, 18:00", 2), ("Bar, 21:00", 2), ("Clean-up, 23:00", 3)]

/-- The number of seats of shift `k`; 0 if there is no such shift. -/
def cap (k : Nat) : Nat := (shifts[k]?.map (·.2)).getD 0

/-- Who holds a seat: (shift, visitor), in the order the seats were taken. -/
structure State where
  seats : List (Nat × Nat) := []

inductive Msg where
  /-- The sender takes a seat in `shift`. -/
  | take (shift : Nat)
  /-- The sender leaves the seat they hold. -/
  | leave
  /-- The sheet is emptied, whoever sends this. -/
  | clear

/-- The visitors in shift `k`, in the order they took their seats. -/
def taken (k : Nat) (s : State) : List Nat := (s.seats.filter (·.1 == k)).map (·.2)

/-- Everyone who holds a seat. -/
def holders (s : State) : List Nat := s.seats.map (·.2)

/-- `who` takes a seat, leaves theirs, or clears the sheet. A take in a full shift, or by a
visitor who already holds a seat, does nothing. -/
def step (who : Nat) : Msg → State → State
  | .take k, s =>
    if (taken k s).length < cap k && !(holders s).contains who then { seats := s.seats ++ [(k, who)] } else s
  | .leave, s => { seats := s.seats.filter (·.2 != who) }
  | .clear, _ => {}

def machine : Sync.Machine State Msg := { init := {}, step }

/-- A message in the log: `t <shift>`, `l` or `c`. -/
def enc : Msg → String
  | .take k => s!"t {k}"
  | .leave => "l"
  | .clear => "c"

/-- A shift number of more than three digits is not read: there are few shifts, a take in a shift
that does not exist does nothing anyway, and a long number would cost every tab that replays the
entry the time to read it. -/
def dec (s : String) : Option Msg :=
  match s.splitOn " " with
  | ["t", k] => if k.length ≤ 3 then k.toNat?.map .take else none
  | ["l"] => some .leave
  | ["c"] => some .clear
  | _ => none

def codec : Sync.Codec Msg := { enc, dec }

/-- What every tab runs: the machine over the strings in the log. -/
def wire : Sync.Machine State String := machine.wire codec

/-- The sheet as text, for tests: `0: 3; 1: 1, 4; 2: ; 3: 2`. -/
def State.render (s : State) : String :=
  "; ".intercalate <| (List.range shifts.length).map fun k =>
    s!"{k}: " ++ ", ".intercalate ((taken k s).map toString)

end Seats

/-! ## The program -/

inductive Ui where
  | take (k : Nat)
  | leave
  | clear
  /-- Nothing shared and nothing local: any input resumes a tab that has stopped asking. -/
  | resume

abbrev Msg := Sync.Msg Ui

/-- A take, a leave or a clear is a shared message; nothing stays local to the tab. -/
def uiUpdate : Ui → Unit → Seats.State → Unit × List Seats.Msg
  | .take k, _, _ => ((), [.take k])
  | .leave, _, _ => ((), [.leave])
  | .clear, _, _ => ((), [.clear])
  | .resume, _, _ => ((), [])

def visitor (i : Nat) : String := s!"Visitor {i}"

def shiftRow (st : Sync.Status) (s : Seats.State) (k : Nat) (label : String) (cap : Nat) : Html Msg :=
  let who := Seats.taken k s
  let mine := st.id.any who.contains
  let seated := st.id.any (Seats.holders s).contains;
  <tr>
    <th>{label}</th>
    <td id={s!"count-{k}"}>{who.length}/{cap}</td>
    <td id={s!"who-{k}"}>{", ".intercalate (who.map visitor)}</td>
    <td>
      {if mine then <button id={s!"leave-{k}"} disabled={st.lost || st.full} onClick={.ui .leave}>Leave</button>
       else <button id={s!"take-{k}"} disabled={who.length ≥ cap || seated || st.id.isNone || st.lost || st.full} onClick={.ui (.take k)}>Take a seat</button>}
    </td>
  </tr>

def view (_ : Unit) (s : Seats.State) (st : Sync.Status) : Html Msg :=
  <main class="together">
    <h1>Who does which shift?</h1>
    <p id="me">
      {if st.lost then "This sheet is gone: the server started a new one. Reload this page to join it."
       else match st.id with
         | none => "Joining…"
         | some i => s!"You are {visitor i}."}
    </p>
    <p id="paused" if={st.paused && !st.lost}>
      This tab stopped asking for changes after a while without input.{" "}
      <button id="resume" onClick={.ui .resume}>Resume</button>
    </p>
    <p id="full" if={st.full && !st.lost}>
      This tab holds {st.pending} changes the server has not confirmed yet, and takes no more until some are.
    </p>
    <table class="shifts"><tbody>
      {...(Seats.shifts.zipIdx.map fun ((label, cap), k) => shiftRow st s k label cap).toArray}
    </tbody></table>
    <p>
      <button id="clear" disabled={st.id.isNone || st.lost || st.full} onClick={.ui .clear}>Clear the sheet</button>
    </p>
    <p id="state">{s.render}</p>
    <p id="status">
      <label><input id="online" type="checkbox" checked={st.online} onCheck={.online} />{" "}online</label>
      {" · "}received: <span id="seen">{st.seen}</span>
      {" · "}pending: <span id="pending">{st.pending}</span>
      {" · "}replies: <span id="syncs">{st.syncs}</span>
      {" · "}replays: <span id="replays">{st.replays}</span>
      {" · "}failed requests: <span id="errors">{st.errors}</span>
    </p>
  </main>

def app : Sync.Shared Seats.State Seats.Msg Unit Ui :=
  { machine := Seats.machine, codec := Seats.codec, initLocal := fun _ => (), update := uiUpdate, view }

def program : Program (Sync.Model Seats.State Unit) Msg := app.program

end Together
