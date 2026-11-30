module
public import Together
public import TogetherProofs
public import LeanUI.Sync.App
public import LeanUI.Proofs.Sync
/-!
# Merge-step probe: the per-screen rule under any network behaviour

`Sync.Sys.screen_inv` (the spike) is about a system model: genuine slices of one log, ids nobody
else uses. This file asks for less and gets more for the *per-screen* rule: it is a statement about
the real `Program` (`Shared.program`, glue included) and every list of its messages. A message of
that program is a UI event, a timer tick, or an HTTP response of any status and any body, so
"every list of messages" covers a server that lies, a forged identity and a broken transport.
What such a server can still break is agreement between tabs and "nothing lost": those keep the
spike's assumptions.
-/
@[expose] public section
namespace LeanUI.Sync
variable {σ μ L ι : Type}

/-- The confirmed state is a run from `init` over some list of log strings. -/
def Model.Good (wire : Machine σ String) (m : Model σ L) : Prop :=
  ∃ ss : List String, m.client.confirmed = wire.run wire.init ss

theorem request_client (m : Model σ L) : (request (ι := ι) m).1.client = m.client := by
  unfold request; split; · rfl
  split; · rfl
  split <;> rfl

theorem poll_client (m : Model σ L) : (poll (ι := ι) m).1.client = m.client := by
  unfold poll; split <;> rfl

theorem kick_client (m : Model σ L) : (kick (ι := ι) m).1.client = m.client := by
  simp [kick, poll_client, request_client]

theorem act_confirmed (c : Client σ String) (x : String) : (c.act x).1.confirmed = c.confirmed := rfl

theorem foldl_act_confirmed {α : Type} (f : α → String) (xs : List α) (c : Client σ String) :
    (xs.foldl (fun c x => (c.act (f x)).1) c).confirmed = c.confirmed := by
  induction xs generalizing c with
  | nil => rfl
  | cons x xs ih => simp [List.foldl_cons, ih, act_confirmed]

/-- Whatever a reply contains, the confirmed state moves by running the machine over some strings. -/
theorem receive_confirmed (wire : Machine σ String) (c : Client σ String) (start : Nat) (ops : List (Op String)) :
    ∃ extra : List String, (c.receive wire start ops).confirmed = wire.run c.confirmed extra := by
  unfold Client.receive
  split
  · exact ⟨_, rfl⟩
  · exact ⟨[], rfl⟩

theorem Model.Good.receive {wire : Machine σ String} {m : Model σ L} (h : m.Good wire) (start : Nat) (ops : List (Op String))
    (m' : Model σ L) (hm : m'.client = m.client.receive wire start ops) : m'.Good wire := by
  obtain ⟨ss, hss⟩ := h
  obtain ⟨extra, he⟩ := receive_confirmed wire m.client start ops
  exact ⟨ss ++ extra, by rw [hm, he, hss, Machine.run_append]⟩

theorem Model.Good.of_client {wire : Machine σ String} {m m' : Model σ L} (h : m.Good wire) (hc : m'.client = m.client) :
    m'.Good wire := by
  obtain ⟨ss, hss⟩ := h; exact ⟨ss, by rw [hc, hss]⟩

/-- A reply of any status and body keeps the invariant. -/
theorem applyReply_good (wire : Machine σ String) (r : Response) (m m' : Model σ L) (h : m.Good wire)
    (hr : applyReply wire r m = some m') : m'.Good wire := by
  unfold applyReply at hr
  split at hr
  · cases hr; exact h
  · split at hr
    · cases hr; exact h.of_client rfl
    · split at hr
      · cases hr
      · split at hr
        · cases hr; exact h.of_client rfl
        · cases hr; exact h.receive _ _ _ rfl

/-- **One step of the real program keeps the invariant**, whatever the message: a UI event, a
tick, or a response with any status and any body. -/
theorem Shared.step_good (app : Shared σ μ L ι) (x : Msg ι) (m : Model σ L) (h : m.Good app.wire) :
    (app.step x m).1.Good app.wire := by
  cases x with
  | ui u =>
    simp only [Shared.step]
    split
    · exact h.of_client rfl
    · refine Model.Good.of_client (m := { m with loc := _, client := _ }) ?_ (request_client _)
      obtain ⟨ss, hss⟩ := h
      exact ⟨ss, by rw [foldl_act_confirmed]; exact hss⟩
  | tick => exact h.of_client (kick_client _)
  | online b => exact Model.Good.of_client (m := { m with online := b }) (h.of_client rfl) (kick_client _)
  | joined r =>
    simp only [Shared.step]
    split
    · refine Model.Good.of_client (m := { m with busy := false, joined := true, epoch := _, client := Client.new app.wire _ }) ?_ (kick_client _)
      exact ⟨[], rfl⟩
    · exact h.of_client rfl
  | synced r =>
    simp only [Shared.step]
    split
    · exact h.of_client rfl
    · next m' hm' =>
      have hg := applyReply_good app.wire r _ m' (h.of_client (m' := { m with busy := false }) rfl) hm'
      split
      · exact hg
      · exact hg.of_client (request_client _)
  | polled r =>
    simp only [Shared.step]
    split
    · exact h.of_client rfl
    · next m' hm' =>
      have hg := applyReply_good app.wire r _ m' (h.of_client (m' := { m with polling := false }) rfl) hm'
      exact hg.of_client (poll_client _)

/-- The program's model after any list of its messages. -/
def Shared.after (app : Shared σ μ L ι) (flags : String) (msgs : List (Msg ι)) : Model σ L :=
  msgs.foldl (fun m x => (app.program.update x m).1) (app.program.init flags).1

theorem Shared.after_good (app : Shared σ μ L ι) (flags : String) (msgs : List (Msg ι)) :
    (app.after flags msgs).Good app.wire := by
  unfold Shared.after
  suffices ∀ m : Model σ L, m.Good app.wire → (msgs.foldl (fun m x => (app.program.update x m).1) m).Good app.wire from
    this _ (Model.Good.of_client (m := { loc := app.initLocal flags, client := Client.new app.wire 0, long := flags == "long" })
      ⟨[], rfl⟩ (request_client _))
  induction msgs with
  | nil => intro m h; exact h
  | cons x xs ih => intro m h; exact ih _ (app.step_good x m h)

/-- **Every screen of the real program is a replay**, under any network behaviour: what the
program shows is the machine run from `init` over some list of strings. -/
theorem Shared.shown_is_run (app : Shared σ μ L ι) (flags : String) (msgs : List (Msg ι)) :
    ∃ ss : List String, (app.after flags msgs).client.view app.wire = app.wire.run app.wire.init ss := by
  obtain ⟨ss, hss⟩ := app.after_good flags msgs
  exact ⟨ss ++ (app.after flags msgs).client.pending, by rw [Client.view, hss, Machine.run_append]⟩

end LeanUI.Sync

namespace Together.Proofs
open LeanUI.Sync Together Together.Seats

/-- **The sheet the Together program shows is valid after every list of its messages**: clicks,
ticks, and HTTP responses of any status and any body, in any order. No assumption about the
server, about other tabs or about identity. -/
theorem program_ok (flags : String) (msgs : List Together.Msg) :
    Ok ((Together.app.after flags msgs).client.view wire) := by
  obtain ⟨ss, hss⟩ := Together.app.shown_is_run flags msgs
  have : Together.app.wire = wire := rfl
  rw [this] at hss
  rw [hss]; exact wire_ok ss

/-- info: 'Together.Proofs.program_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms program_ok

end Together.Proofs
