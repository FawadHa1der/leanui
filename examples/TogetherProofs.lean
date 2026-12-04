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

What the page renders (the last section). These are about the values `Together.view` is given to
draw, after every list of the program's messages. They are not about the DOM a browser builds
from them: `tests/browser/together.mjs` checks that.

* `view_reads`: the view reads the sheet through `Together.row` and `Together.missed` only.
* `page_seats_le`, `page_one_seat`: no row has more visitors than seats, and no visitor id is in
  two seats.
* `page_take`, `page_leave`: "Take a seat" is enabled only where the tab's own sheet has a free
  seat and its visitor holds none, and "Leave" only where its visitor holds a seat.
* `missed_spec`, `take_missed`: when the page says that a request left its visitor without the
  seat; and, about the sheet's step alone, that the three reasons it names are all there are.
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

/-! ## What the page renders

`Together.view` reads the sheet through `Together.row` and `Together.missed` only (`view_reads`),
and `LeanUI.Sync.Shared.view_eq` says which sheet and which status the program hands to it. So
`shownRow` below is what the view is given to render of one shift. The theorems are about these
values, not about the DOM a browser builds from them. -/

/-- **The view reads the sheet through `row` and `missed` only.** With the same local state and
the same status, two sheets that have the same rows and the same `missed` give the same `Html`.
So whatever the view draws of the sheet, it draws from those values. -/
theorem view_reads (asked : Option Nat) (s s' : State) (st : Status)
    (hrow : ∀ k, row st s k = row st s' k) (hmissed : missed asked s st = missed asked s' st) :
    Together.view asked s st = Together.view asked s' st := by
  have h : (fun k => (k, row st s k)) = (fun k => (k, row st s' k)) := funext fun k => by rw [hrow k]
  simp only [Together.view, h, hmissed]

/-- The row of shift `k` that the page's view is given after `init flags` and the program's
messages `msgs`. -/
def shownRow (flags : String) (msgs : List Together.Msg) (k : Nat) : Row :=
  row (Together.app.after flags msgs).status (Together.app.shown (Together.app.after flags msgs)) k

/-- In a list of seats where nobody holds two, a visitor's shift is determined. -/
theorem seat_unique : ∀ (l : List (Nat × Nat)), (l.map (·.2)).Nodup → ∀ {a b v : Nat},
    (a, v) ∈ l → (b, v) ∈ l → a = b
  | [], _, _, _, _, h, _ => by simp at h
  | p :: l, hn, a, b, v, ha, hb => by
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at hn
    rcases List.mem_cons.1 ha with ha | ha <;> rcases List.mem_cons.1 hb with hb | hb
    · exact (congrArg Prod.fst ha).trans (congrArg Prod.fst hb).symm
    · exact absurd (congrArg Prod.snd ha) (hn.1 (b, v) hb)
    · exact absurd (congrArg Prod.snd hb) (hn.1 (a, v) ha)
    · exact seat_unique l hn.2 ha hb

/-- A visitor is in shift `k` exactly when the sheet has the seat (`k`, visitor). -/
theorem mem_taken {k v : Nat} {s : State} : v ∈ taken k s ↔ (k, v) ∈ s.seats := by
  simp [taken]

/-- On a sheet that keeps the rule, no visitor is twice in a shift, and none is in two shifts. -/
theorem Ok.one_seat {s : State} (h : Ok s) (k j v : Nat) :
    (taken k s).Nodup ∧ (v ∈ taken k s → v ∈ taken j s → k = j) :=
  ⟨h.1.sublist (List.filter_sublist.map _), fun hk hj => seat_unique s.seats h.1 (mem_taken.1 hk) (mem_taken.1 hj)⟩

/-- **No shift shows more visitors than it has seats**, after every list of the program's
messages: `who` is never longer than `cap`. -/
theorem page_seats_le (flags : String) (msgs : List Together.Msg) (k : Nat) :
    (shownRow flags msgs k).who.length ≤ (shownRow flags msgs k).cap :=
  (program_ok flags msgs).2 k

/-- **No visitor shows in two seats**, after every list of the program's messages: no id is twice
in the row of a shift, and no id is in the rows of two shifts. -/
theorem page_one_seat (flags : String) (msgs : List Together.Msg) (k j v : Nat) :
    (shownRow flags msgs k).who.Nodup ∧
      (v ∈ (shownRow flags msgs k).who → v ∈ (shownRow flags msgs j).who → k = j) :=
  (program_ok flags msgs).one_seat k j v

/-- For every status and every sheet: where `row` enables "Take a seat", the tab has an id, the
sheet has a free seat in the shift, and that id holds no seat on the sheet. -/
theorem row_take {st : Status} {s : State} {k : Nat} (h : (row st s k).canTake = true) :
    (taken k s).length < cap k ∧ ∃ i, st.id = some i ∧ i ∉ holders s := by
  simp only [row, canSend, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hid, _⟩, _⟩, hfree⟩, hnone⟩ := h
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hid
  refine ⟨hfree, i, hi, fun hmem => ?_⟩
  simp [hi, hmem] at hnone

/-- For every status and every sheet: where `row` enables "Leave", the tab has an id that holds a
seat in the shift. -/
theorem row_leave {st : Status} {s : State} {k : Nat} (h : (row st s k).canLeave = true) :
    ∃ i, st.id = some i ∧ i ∈ taken k s := by
  simp only [row, Bool.and_eq_true, Option.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
  exact h.2

/-- **"Take a seat" is enabled only where this tab's sheet has a free seat and its visitor holds
no seat**, after every list of the program's messages. "This tab's sheet" is the one the program
shows: another tab, or the log, may hold something else. -/
theorem page_take (flags : String) (msgs : List Together.Msg) (k : Nat)
    (h : (shownRow flags msgs k).canTake = true) :
    (shownRow flags msgs k).who.length < (shownRow flags msgs k).cap ∧
      ∃ i, (Together.app.after flags msgs).status.id = some i ∧
        i ∉ holders (Together.app.shown (Together.app.after flags msgs)) :=
  row_take h

/-- **"Leave" is enabled only where this tab's visitor holds a seat**, after every list of the
program's messages. -/
theorem page_leave (flags : String) (msgs : List Together.Msg) (k : Nat)
    (h : (shownRow flags msgs k).canLeave = true) :
    ∃ i, (Together.app.after flags msgs).status.id = some i ∧ i ∈ (shownRow flags msgs k).who :=
  row_leave h

/-- When the page says that a request left its visitor without the seat (`missed`): the visitor
last asked for shift `k`, nothing of the tab is pending, its log is not lost, and its id holds no
seat in shift `k` on the sheet. -/
theorem missed_spec {asked : Option Nat} {s : State} {st : Status} {k : Nat}
    (h : missed asked s st = some k) :
    asked = some k ∧ st.pending = 0 ∧ st.lost = false ∧ ∃ i, st.id = some i ∧ i ∉ taken k s := by
  simp only [missed, Option.filter_eq_some_iff, row, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true',
    Option.any_eq_false, List.contains_eq_mem, decide_eq_false_iff_not] at h
  obtain ⟨hk, ⟨⟨hp, hl⟩, hid⟩, hmine⟩ := h
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 hid
  exact ⟨hk, hp, hl, i, hi, hmine i hi⟩

/-- A seat stays through every entry of another sender that is not a clear. -/
theorem run_keeps (who k : Nat) : ∀ (post : List (Nat × Seats.Msg)) (s : State),
    (∀ e ∈ post, e.1 ≠ who ∧ e.2 ≠ .clear) → (k, who) ∈ s.seats → (k, who) ∈ (machine.run s post).seats
  | [], _, _, h => h
  | e :: post, s, hpost, h =>
    run_keeps who k post _ (fun x hx => hpost x (List.mem_cons_of_mem _ hx))
      ((step_other e.1 e.2 s k who (hpost e List.mem_cons_self).1.symm (hpost e List.mem_cons_self).2).2 h)

/-- **Why a request can leave its sender without the seat**: the three reasons the page names are
all there are. Take any sheet `s`, apply `who`'s take of shift `k`, then any entries of other
senders. If `who` holds no seat in shift `k` afterwards, then shift `k` was full in `s`, or `who`
already held a seat in `s`, or one of the later entries is a clear.

This is about the sheet's step. That a tab's request is in the log it has replayed once nothing
of the tab is pending is `LeanUI.Sync.Sys.nothing_lost`, in the model with one honest log. -/
theorem take_missed (who k : Nat) (s : State) (post : List (Nat × Seats.Msg))
    (hpost : ∀ e ∈ post, e.1 ≠ who)
    (h : who ∉ taken k (machine.run (step who (.take k) s) post)) :
    cap k ≤ (taken k s).length ∨ who ∈ holders s ∨ ∃ e ∈ post, e.2 = .clear := by
  by_cases hfull : cap k ≤ (taken k s).length
  · exact .inl hfull
  by_cases hseated : who ∈ holders s
  · exact .inr (.inl hseated)
  by_cases hclear : ∃ e ∈ post, e.2 = .clear
  · exact .inr (.inr hclear)
  refine absurd (mem_taken.2 (run_keeps who k post _ (fun e he => ⟨hpost e he, fun hc => hclear ⟨e, he, hc⟩⟩) ?_)) h
  have hlt : (taken k s).length < cap k := by omega
  simp [step, hlt, hseated]

/-- info: 'Together.Proofs.view_reads' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms view_reads
/-- info: 'Together.Proofs.page_seats_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms page_seats_le
/-- info: 'Together.Proofs.page_one_seat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms page_one_seat
/-- info: 'Together.Proofs.page_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms page_take
/-- info: 'Together.Proofs.page_leave' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms page_leave
/-- info: 'Together.Proofs.missed_spec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms missed_spec
/-- info: 'Together.Proofs.take_missed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms take_missed

end Together.Proofs
