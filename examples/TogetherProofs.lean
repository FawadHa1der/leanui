module
public import Together
public import LeanUI.Proofs.Sync
public import LeanUI.Proofs.SyncApp
/-!
# What is proved about Together

The sheet's rule is `Ok`: no shift has more people than seats, and nobody holds two seats.
"Nobody" is no visitor id, which is a tab: the rule cannot know that two tabs are one person.

* `step_ok`, `run_ok`: every message keeps the rule, whoever sent it, so it holds after every
  list of (sender, message) entries. This is a statement about one pure function.
* `wire_ok`: the same over a log of strings, strings that do not decode included.
* `program_ok`: **the sheet the Together program shows keeps the rule after every list of the
  program's messages**: clicks, timer ticks, and responses of any status and any body. No
  assumption about the server, other tabs or identity (`LeanUI.Sync.Shared.shown_inv`). "Shows"
  is the sheet the program hands to `Together.view`; nothing here is about the `Html` that the
  view makes of it.
* `screen_ok`: the rule on every tab's screen after every schedule of the whole-system model
  (`LeanUI.Sync.Sys.wire_screen_inv`).

What the sender's id gives:

* `step_other`: a take or a leave recorded under one visitor's id never gives another visitor a
  seat and never takes one away from them. Whether the id recorded with a log entry is the tab
  that sent it is the sequencer's business, outside these proofs.
* `step_clear`: a clear empties the sheet, whoever sent it. So any visitor can take every seat
  away from everybody: that is the one message that reaches beyond its sender.

What the rule does not say:

* `take_full_noop`, `take_seated_noop`: taking a seat in a full shift, or while holding one, does
  nothing, on every screen alike. So a click on "Take a seat" is not a promise of a seat.
-/
@[expose] public section
namespace Together.Proofs
open Together.Seats LeanUI.Sync

/-- Nobody holds two seats, and no shift has more people than seats. -/
def Ok (s : State) : Prop := (holders s).Nodup ∧ ∀ k, (taken k s).length ≤ cap k

/-- Every message keeps the rule, whatever the sheet and whoever sent it. -/
theorem step_ok (who : Nat) (m : Seats.Msg) (s : State) (h : Ok s) : Ok (step who m s) := by
  cases m with
  | take k =>
    simp only [step]
    split
    · next hc =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem,
        decide_eq_false_iff_not] at hc
      obtain ⟨hlt, hnot⟩ := hc
      refine ⟨?_, fun j => ?_⟩
      · simp only [holders, List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.2 ⟨h.1, by simp, ?_⟩
        intro a ha b hb
        simp only [List.mem_singleton] at hb
        subst hb
        intro e; subst e
        exact hnot ha
      · simp only [taken, List.filter_append, List.map_append, List.length_append, List.length_map]
        by_cases hj : k = j
        · subst hj
          simp only [taken, List.length_map] at hlt
          simp; omega
        · have : (k == j) = false := by simpa using hj
          simp [this]
          simpa [taken] using h.2 j
    · exact h
  | leave =>
    simp only [step]
    refine ⟨?_, fun j => ?_⟩
    · exact h.1.sublist ((List.filter_sublist).map _)
    · simp only [taken, List.length_map]
      exact Nat.le_trans ((List.filter_sublist.filter _).length_le) (by simpa [taken] using h.2 j)
  | clear => exact ⟨List.nodup_nil, fun _ => Nat.zero_le _⟩

/-- **Any list of (sender, message) entries, from the empty sheet.** -/
theorem run_ok (es : List (Nat × Seats.Msg)) : Ok (machine.run machine.init es) :=
  machine.run_inv Ok ⟨List.nodup_nil, fun _ => Nat.zero_le _⟩ step_ok es

/-- Whatever strings are in the log, under whatever ids: strings that do not decode and strings
no honest tab would send included. -/
theorem wire_ok (es : List (Nat × String)) : Ok (wire.run wire.init es) :=
  wire_inv machine codec Ok run_ok es

/-- **The sheet the Together program shows keeps the rule after every list of its messages**:
clicks, ticks, and responses of any status and any body, in any order. No assumption about the
server, other tabs or identity. -/
theorem program_ok (flags : String) (msgs : List Together.Msg) :
    Ok (Together.app.shown (Together.app.after flags msgs)) :=
  Together.app.shown_inv Ok run_ok flags msgs

/-- **Every screen of the model, always.** After any schedule of clicks, deliveries (late,
repeated, reordered, never), replies (stale, overlapping, repeated) and ops injected under any
id, what tab `i` shows, its unconfirmed changes included, keeps the rule. -/
theorem screen_ok (evs : List (Ev String)) (i : Nat) :
    Ok (((Sys.run wire (Sys.init wire) evs).clients i).view wire) :=
  Sys.wire_screen_inv machine codec Ok run_ok evs i

/-- **A take or a leave moves only its sender's seat.** Whatever `who` sends, except `clear`, any
other visitor `v` holds exactly the seats they held before. -/
theorem step_other (who : Nat) (m : Seats.Msg) (s : State) (k v : Nat) (hv : v ≠ who) (hm : m ≠ .clear) :
    (k, v) ∈ (step who m s).seats ↔ (k, v) ∈ s.seats := by
  cases m with
  | take j =>
    simp only [step]
    split
    · simp [hv]
    · rfl
  | leave => simp [step, hv]
  | clear => exact absurd rfl hm

/-- **A clear empties the sheet**, whoever sends it and whoever holds a seat. -/
theorem step_clear (who : Nat) (s : State) : (step who .clear s).seats = [] := rfl

/-- The limit of the rule: taking a seat in a full shift does nothing, on every screen alike. So
"you clicked Take" does not mean "you have the seat". -/
theorem take_full_noop (who k : Nat) (s : State) (h : cap k ≤ (taken k s).length) :
    step who (.take k) s = s := by
  simp only [step]
  split
  · next hc =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    omega
  · rfl

/-- A visitor who holds a seat cannot take another one: they have to leave theirs first. -/
theorem take_seated_noop (who k : Nat) (s : State) (h : who ∈ holders s) :
    step who (.take k) s = s := by
  simp [step, h]

/-! The build fails if any of these ever depends on `sorryAx` or on a non-standard axiom. -/

/-- info: 'Together.Proofs.run_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms run_ok
/-- info: 'Together.Proofs.wire_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms wire_ok
/-- info: 'Together.Proofs.program_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_ok
/-- info: 'Together.Proofs.screen_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms screen_ok
/-- info: 'Together.Proofs.step_other' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms step_other
/-- info: 'Together.Proofs.step_clear' depends on axioms: [propext] -/
#guard_msgs in #print axioms step_clear
/-- info: 'Together.Proofs.take_full_noop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms take_full_noop
/-- info: 'Together.Proofs.take_seated_noop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms take_seated_noop

end Together.Proofs
