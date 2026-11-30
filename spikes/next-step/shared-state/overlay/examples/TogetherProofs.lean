module
public import Together
public import TodoMVCProofs
public import RosterProofs
public import LeanUI.Proofs.Sync
/-!
# What is proved about the Together page (spike)

`step_ok`: every message keeps the sheet valid (`Ok`: no shift over its seats, nobody in two
seats), whatever the sheet and whatever the message. That is a statement about one pure function.
`screen_ok` is the same statement about every screen of every visitor at every moment, and its
proof is one line: `LeanUI.Sync.Sys.screen_inv`.

`todomvc_screen_keys` does the same for the existing TodoMVC proof, unchanged.
-/
@[expose] public section
namespace Together.Proofs
open Together.Seats LeanUI.Sync

def names (s : State) : List String := s.seats.map (·.2)

/-- Nobody holds two seats, and no shift has more people than seats. -/
def Ok (s : State) : Prop := (names s).Nodup ∧ ∀ k, (taken k s).length ≤ cap k

theorem step_ok (m : Seats.Msg) (s : State) (h : Ok s) : Ok (step m s) := by
  cases m with
  | take k who =>
    simp only [step]
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hc
      obtain ⟨hlt, hnot⟩ := hc
      refine ⟨?_, fun j => ?_⟩
      · simp only [names, List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨h.1, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro e; subst e
        exact hnot ha
      · simp only [taken, List.filter_append, List.length_append]
        by_cases hj : k = j
        · subst hj
          simp only [taken] at hlt
          simp; omega
        · have : (k == j) = false := by simpa using hj
          simp [this]
          exact h.2 j
    · exact h
  | leave k who =>
    simp only [step]
    refine ⟨?_, fun j => ?_⟩
    · exact h.1.sublist ((List.filter_sublist).map _)
    · exact Nat.le_trans ((List.filter_sublist.filter _).length_le) (h.2 j)

/-- Any list of messages, from the empty sheet. -/
theorem run_ok (ms : List Seats.Msg) : Ok (machine.run machine.init ms) := by
  suffices ∀ s, Ok s → Ok (machine.run s ms) from
    this _ ⟨List.nodup_nil, fun _ => Nat.zero_le _⟩
  induction ms with
  | nil => intro s h; exact h
  | cons m rest ih => intro s h; exact ih _ (step_ok m s h)

/-- Whatever strings are in the log: malformed ones and ones no honest tab would send included. -/
theorem wire_ok (ss : List String) : Ok (wire.run wire.init ss) :=
  wire_inv machine codec Ok run_ok ss

/-- **Every screen, always.** After any schedule of clicks, deliveries (late, repeated, reordered,
never) and replies (stale, overlapping, repeated), what tab `i` shows, its unconfirmed changes
included, has no shift over its seats and nobody in two seats. -/
theorem screen_ok (evs : List (Ev String)) (i : Nat) :
    Ok (((Sys.run wire (Sys.init wire) evs).clients i).view wire) :=
  Sys.screen_inv wire Ok wire_ok evs i

/-- The limit of the guarantee: taking a seat that is full does nothing, on every screen alike.
So "you clicked Take" does not mean "you have the seat". -/
theorem take_full_noop (k : Nat) (who : String) (s : State) (h : cap k ≤ (taken k s).length) :
    step (.take k who) s = s := by
  simp only [step]
  split
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  · rfl

/-! ## The existing TodoMVC proof, on every screen of a shared TodoMVC -/

def todoMachine (url : String) : Machine TodoMVC.Model TodoMVC.Msg :=
  { init := (TodoMVC.init url).1, step := TodoMVC.step }

/-- After any schedule, on every tab, the keyed list's keys are duplicate-free (the precondition of
`LeanUI.Proofs.Keyed.plan_correct`): `TodoMVC.Proofs.steps_inv`, with no new proof about the app.
(This is about TodoMVC's `step` as a shared machine; the TodoMVC page itself is not shared.) -/
theorem todomvc_screen_keys (url : String) (evs : List (Ev TodoMVC.Msg)) (i : Nat) :
    TodoMVC.Proofs.Inv (((Sys.run (todoMachine url) (Sys.init (todoMachine url)) evs).clients i).view (todoMachine url)) :=
  Sys.screen_inv (todoMachine url) TodoMVC.Proofs.Inv (fun ms => TodoMVC.Proofs.steps_inv ms url) evs i

/-! ## The existing Roster proof, on every screen of a shared Roster -/

def rosterMachine : Machine Roster.Model Roster.Msg := { init := Roster.init, step := Roster.Proofs.step }

/-- After any schedule, no tab shows an unchecked answer: a roster on any screen is valid for the
problem on that screen, and "impossible" means no valid roster exists. `Roster.Proofs.steps_inv`,
unchanged. (About Roster's `update` without its commands as a shared machine: who runs the
notary's request is not addressed, and the Roster page itself is not shared.) -/
theorem roster_screen_checked (evs : List (Ev Roster.Msg)) (i : Nat) :
    Roster.Proofs.Inv (((Sys.run rosterMachine (Sys.init rosterMachine) evs).clients i).view rosterMachine) :=
  Sys.screen_inv rosterMachine Roster.Proofs.Inv Roster.Proofs.steps_inv evs i

/-- info: 'Together.Proofs.roster_screen_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms roster_screen_checked
/-- info: 'Together.Proofs.screen_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms screen_ok
/-- info: 'Together.Proofs.todomvc_screen_keys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms todomvc_screen_keys
/-- info: 'Together.Proofs.take_full_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms take_full_noop

end Together.Proofs
