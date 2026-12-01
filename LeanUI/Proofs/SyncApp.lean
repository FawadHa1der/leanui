module
public import LeanUI.Sync.App
public import LeanUI.Proofs.Sync
/-!
# The per-screen rule for the real program, under any network behaviour

`LeanUI.Proofs.Sync` is about a model of the whole system: one log, replies that are slices of
it, ids nobody else uses. This module assumes none of that. It is about the real `Program` of a
shared app (`Shared.program`: the wrapper's glue and its use of the text format included), and
about every list of that program's messages. Such a message is a UI event, a timer tick, or an
HTTP response of any status and any body, so "every list of messages" covers a server that lies,
a broken transport and replies meant for another tab. Nor is any part of the wrapper assumed to
work: what it does with the secret, the idle stop, the requests it gives up, the bound of its
queue and its two transports is part of the program these theorems are about.

* `Shared.shown_is_run`: for any shared app, any flags and every list of the program's messages,
  the shared state the program shows is the machine run from `init` over some list of (sender,
  string) entries.
* `Shared.shown_inv`: so a rule the app has proved for every list of (sender, message) entries
  holds on what the program shows, with no assumption about the server, other tabs or identity.
* `Shared.pending_le`: after every such list the tab holds at most `maxPending` unconfirmed
  messages.

"What the program shows" is `Shared.shown`: the shared state `Shared.program` hands to the app's
`view` (`Shared.view_eq`). Nothing here is about the `Html` the app's `view` makes of it.

Not given by these theorems: agreement between tabs, and that nothing a user did is lost. Those
compare a screen with another screen or with what its user did, a server that lies can break
them, and they are proved for the model only, under its assumptions.

Trusted here: that the runtime runs a program as `Shared.after` does, `init` once and then
`update` on one message at a time, and shows `view` of the model it has. That is `LeanUI.App`,
which no proof covers; `tests/Sync.lean` checks it on one short run in the DOM model.

No `sorry`, standard axioms only: the `#guard_msgs` blocks at the end check that on every
`lake build` for the four theorems named above, and so for everything their proofs use.
-/
@[expose] public section
namespace LeanUI.Sync

variable {σ μ L ι : Type}

/-! ## One client, any reply -/

/-- The client's confirmed state is the machine run from `init` over some list of entries. -/
def Client.IsReplay (wire : Machine σ String) (c : Client σ String) : Prop :=
  ∃ es : List (Nat × String), c.confirmed = wire.run wire.init es

theorem Client.isReplay_new (wire : Machine σ String) (id : Nat) : (Client.new wire id).IsReplay wire :=
  ⟨[], rfl⟩

theorem Client.IsReplay.act {wire : Machine σ String} {c : Client σ String} (h : c.IsReplay wire)
    (x : String) : (c.act x).IsReplay wire := h

/-- **Whatever a reply contains**, entries no sequencer logged and a wrong `start` included, the
confirmed state stays a run from `init`: `receive` only ever runs the machine over entries. -/
theorem Client.IsReplay.receive {wire : Machine σ String} {c : Client σ String} (h : c.IsReplay wire)
    (start : Nat) (entries : List (Nat × String)) : (c.receive wire start entries).IsReplay wire := by
  obtain ⟨es, hes⟩ := h
  unfold Client.receive
  split
  · exact ⟨es ++ entries.drop (c.seen - start), by simp only [hes, Machine.run_append]⟩
  · exact ⟨es, hes⟩

/-- So what the client shows is a run from `init` too: its pending messages are more entries. -/
theorem Client.IsReplay.view {wire : Machine σ String} {c : Client σ String} (h : c.IsReplay wire) :
    ∃ es : List (Nat × String), c.view wire = wire.run wire.init es := by
  obtain ⟨es, hes⟩ := h
  exact ⟨es ++ c.pending.map fun m => (c.id, m), by rw [Client.view, hes, Machine.run_append]⟩

/-! ## The program's glue leaves the client alone, except to act and to receive -/

theorem request_client (m : Model σ L) : (request (ι := ι) m).1.client = m.client := by
  unfold request; split; · rfl
  split; · rfl
  split <;> rfl

theorem poll_client (m : Model σ L) : (poll (ι := ι) m).1.client = m.client := by
  unfold poll; split <;> rfl

theorem kick_client (m : Model σ L) : (kick (ι := ι) m).1.client = m.client := by
  simp [kick, poll_client, request_client]

theorem giveUp_client (m : Model σ L) : (giveUp m).client = m.client := rfl

/-- The three ends of a UI message: all of them leave the client as it is. -/
theorem ui_client (resumes : Bool) (texts : List String) (m : Model σ L) :
    (if resumes then kick (ι := ι) m else if texts.isEmpty then (m, .none) else request m).1.client = m.client := by
  split
  · exact kick_client m
  · split
    · rfl
    · exact request_client m

theorem foldl_act_isReplay {wire : Machine σ String} (xs : List String) (c : Client σ String)
    (h : c.IsReplay wire) : (xs.foldl Client.act c).IsReplay wire := by
  induction xs generalizing c with
  | nil => exact h
  | cons x xs ih => exact ih _ (h.act _)

/-- A response of any status and any body keeps the client a replay. -/
theorem onReply_isReplay (wire : Machine σ String) (r : Response) (m : Model σ L)
    (h : m.client.IsReplay wire) : (onReply wire r m).1.client.IsReplay wire := by
  unfold onReply
  split
  · exact h
  · split
    · exact h
    · split
      · exact h
      · split
        · exact h
        · exact h.receive _ _

/-- **One step of the real program keeps the client a replay**, whatever the message: a UI
event, a tick, or a response with any status and any body. -/
theorem Shared.step_isReplay (app : Shared σ μ L ι) (x : Msg ι) (m : Model σ L)
    (h : m.client.IsReplay app.wire) : (app.step x m).1.client.IsReplay app.wire := by
  cases x with
  | ui u => simp only [Shared.step]; rw [ui_client]; exact foldl_act_isReplay _ _ h
  | tick => simp only [Shared.step]; rw [kick_client, giveUp_client]; exact h
  | online b => simp only [Shared.step]; rw [kick_client]; exact h
  | joined r =>
    simp only [Shared.step]
    split
    · exact h
    · split
      · rw [kick_client]; exact Client.isReplay_new _ _
      · exact h
  | synced r =>
    simp only [Shared.step]
    have h' := onReply_isReplay app.wire r { m with busy := false } h
    split
    · rw [request_client]; exact h'
    · exact h'
  | polled r =>
    simp only [Shared.step]
    have h' := onReply_isReplay app.wire r { m with polling := false } h
    split
    · rw [poll_client]; exact h'
    · exact h'

/-! ## Every list of the program's messages -/

/-- The program's model after `init` and any list of its messages, as the runtime computes it
(the commands `update` returns only ever cause more messages, which the list already covers). -/
def Shared.after (app : Shared σ μ L ι) (flags : String) (msgs : List (Msg ι)) : Model σ L :=
  msgs.foldl (fun m x => (app.program.update x m).1) (app.program.init flags).1

theorem Shared.after_isReplay (app : Shared σ μ L ι) (flags : String) (msgs : List (Msg ι)) :
    (app.after flags msgs).client.IsReplay app.wire := by
  unfold Shared.after
  suffices ∀ m : Model σ L, m.client.IsReplay app.wire →
      (msgs.foldl (fun m x => (app.program.update x m).1) m).client.IsReplay app.wire from
    this _ (by show (request _).1.client.IsReplay app.wire; rw [request_client]; exact Client.isReplay_new _ _)
  induction msgs with
  | nil => intro m h; exact h
  | cons x xs ih => intro m h; exact ih _ (app.step_isReplay x m h)

/-- The program's `view` is the app's `view` of the tab's local state, of `Shared.shown` and of
the connection status. -/
theorem Shared.view_eq (app : Shared σ μ L ι) (m : Model σ L) :
    app.program.view m = app.view m.loc (app.shown m) m.status := rfl

/-- **What the real program shows is a replay**, under any network behaviour: after every list
of its messages (UI events, ticks, responses of any status and any body), the shared state it
shows is the machine run from `init` over some list of (sender, string) entries. -/
theorem Shared.shown_is_run (app : Shared σ μ L ι) (flags : String) (msgs : List (Msg ι)) :
    ∃ es : List (Nat × String), app.shown (app.after flags msgs) = app.wire.run app.wire.init es :=
  (app.after_isReplay flags msgs).view

/-- **An app's rule holds on what the real program shows.** A property of the app's machine
proved for every list of (sender, message) entries holds for the shared state the program shows
after every list of its messages, with no assumption about the server, other tabs or identity. -/
theorem Shared.shown_inv (app : Shared σ μ L ι) (P : σ → Prop)
    (hP : ∀ es : List (Nat × μ), P (app.machine.run app.machine.init es))
    (flags : String) (msgs : List (Msg ι)) : P (app.shown (app.after flags msgs)) := by
  obtain ⟨es, hes⟩ := app.shown_is_run flags msgs
  rw [hes]; exact wire_inv app.machine app.codec P hP es

/-! ## The queue of unconfirmed messages is bounded -/

theorem foldl_act_pending (xs : List String) (c : Client σ String) :
    (xs.foldl Client.act c).pending = c.pending ++ xs := by
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons, ih]; simp [Client.act]

theorem Client.receive_pending_le (wire : Machine σ String) (c : Client σ String) (start : Nat)
    (entries : List (Nat × String)) : (c.receive wire start entries).pending.length ≤ c.pending.length := by
  unfold Client.receive
  split
  · simp only [List.length_drop]; omega
  · exact Nat.le_refl _

theorem onReply_pending_le (wire : Machine σ String) (r : Response) (m : Model σ L) :
    (onReply wire r m).1.client.pending.length ≤ m.client.pending.length := by
  unfold onReply
  split
  · exact Nat.le_refl _
  · split
    · exact Nat.le_refl _
    · split
      · exact Nat.le_refl _
      · split
        · exact Nat.le_refl _
        · exact Client.receive_pending_le _ _ _ _

/-- One step of the real program keeps the queue within `maxPending`, whatever the message. -/
theorem Shared.step_pending_le (app : Shared σ μ L ι) (x : Msg ι) (m : Model σ L)
    (h : m.client.pending.length ≤ maxPending) : (app.step x m).1.client.pending.length ≤ maxPending := by
  cases x with
  | ui u =>
    simp only [Shared.step]
    rw [ui_client]
    simp only [foldl_act_pending, List.length_append]
    split
    · simpa using h
    · simp only [List.length_take]; omega
  | tick => simp only [Shared.step]; rw [kick_client, giveUp_client]; exact h
  | online b => simp only [Shared.step]; rw [kick_client]; exact h
  | joined r =>
    simp only [Shared.step]
    split
    · exact h
    · split
      · rw [kick_client]; exact Nat.zero_le _
      · exact h
  | synced r =>
    simp only [Shared.step]
    have h' := Nat.le_trans (onReply_pending_le app.wire r { m with busy := false }) h
    split
    · rw [request_client]; exact h'
    · exact h'
  | polled r =>
    simp only [Shared.step]
    have h' := Nat.le_trans (onReply_pending_le app.wire r { m with polling := false }) h
    split
    · rw [poll_client]; exact h'
    · exact h'

/-- **The queue of unconfirmed messages never holds more than `maxPending`**, after every list of
the program's messages: however long a tab is offline and whatever the server answers. -/
theorem Shared.pending_le (app : Shared σ μ L ι) (flags : String) (msgs : List (Msg ι)) :
    (app.after flags msgs).client.pending.length ≤ maxPending := by
  unfold Shared.after
  suffices ∀ m : Model σ L, m.client.pending.length ≤ maxPending →
      (msgs.foldl (fun m x => (app.program.update x m).1) m).client.pending.length ≤ maxPending from
    this _ (by show (request _).1.client.pending.length ≤ _; rw [request_client]; exact Nat.zero_le _)
  induction msgs with
  | nil => intro m h; exact h
  | cons x xs ih => intro m h; exact ih _ (app.step_pending_le x m h)

/-! ## Axiom audit (checked on every build) -/

/-- info: 'LeanUI.Sync.Shared.shown_is_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.shown_is_run
/-- info: 'LeanUI.Sync.Shared.shown_inv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.shown_inv
/-- info: 'LeanUI.Sync.Shared.view_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.view_eq
/-- info: 'LeanUI.Sync.Shared.pending_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Shared.pending_le

end LeanUI.Sync
