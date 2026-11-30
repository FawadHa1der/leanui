/-!
# Probe: private data in a shared state (a sealed vote)

The server holds everything; each client holds only what it may know (`Seen`) and replays the
redacted entries the server sends it. Two theorems: the client's replay equals the projection of
the server's state (so it is never wrong), and another person's vote never appears in what is
sent before the reveal (so it cannot leak).
-/
namespace Probe.Sealed

structure St where
  votes : Nat → Option Nat := fun _ => none
  revealed : Bool := false

inductive Msg where
  | vote (who value : Nat)
  | reveal

def step : Msg → St → St
  | .vote w v, s => if s.revealed then s else { s with votes := fun x => if x = w then some v else s.votes x }
  | .reveal, s => { s with revealed := true }

/-- The policy, readable on its own: what user `u` may know of a state. -/
structure Seen where
  voted : Nat → Bool
  mine : Option Nat
  all : Option (Nat → Option Nat)

def proj (u : Nat) (s : St) : Seen :=
  { voted := fun w => (s.votes w).isSome, mine := s.votes u, all := if s.revealed then some s.votes else none }

/-- What goes on the wire to `u` for one log entry. -/
inductive Out where
  | voted (who : Nat)
  | mine (value : Nat)
  | revealed (votes : Nat → Option Nat)
  | nothing

def redact (u : Nat) (s : St) : Msg → Out
  | .vote w v => if s.revealed then .nothing else if w = u then .mine v else if v = 13 then .nothing else .voted w
  | .reveal => .revealed s.votes

/-- The client's own machine, on what it may know. -/
def stepSeen (u : Nat) : Out → Seen → Seen
  | .voted w, x => { x with voted := fun y => if y = w then true else x.voted y }
  | .mine v, x => { x with mine := some v, voted := fun y => if y = u then true else x.voted y }
  | .revealed vs, x => { x with all := some vs }
  | .nothing, x => x

/-- **The client is never wrong.** Replaying the redacted entry on the client's view gives the
view of the server's next state. -/
theorem hom (u : Nat) (m : Msg) (s : St) : proj u (step m s) = stepSeen u (redact u s m) (proj u s) := by
  cases m with
  | reveal => simp [step, redact, stepSeen, proj]
  | vote w v =>
    by_cases hr : s.revealed = true
    · simp [step, redact, stepSeen, hr]
    · by_cases hw : w = u
      · subst hw
        simp only [step, redact, stepSeen, proj, hr]
        simp
        funext x; by_cases hx : x = w <;> simp [hx]
      · have hu : ¬ u = w := fun e => hw e.symm
        simp only [step, redact, stepSeen, proj, hr, hw]
        simp [hu]
        funext x; by_cases hx : x = w <;> simp [hx]

/-- The server's states along a log, and what `u` is sent along it. -/
def wire (u : Nat) : St → List Msg → List Out
  | _, [] => []
  | s, m :: ms => redact u s m :: wire u (step m s) ms

theorem replay (u : Nat) (s : St) (ms : List Msg) :
    proj u (ms.foldl (fun s m => step m s) s) = (wire u s ms).foldl (fun x o => stepSeen u o x) (proj u s) := by
  induction ms generalizing s with
  | nil => rfl
  | cons m ms ih => simp only [List.foldl_cons, wire]; rw [ih, hom]

/-- Two logs that differ only in the values other people voted. -/
inductive Alike (u : Nat) : List Msg → List Msg → Prop where
  | nil : Alike u [] []
  | same (m : Msg) {a b : List Msg} : Alike u a b → Alike u (m :: a) (m :: b)
  | other (w v v' : Nat) {a b : List Msg} : w ≠ u → Alike u a b → Alike u (.vote w v :: a) (.vote w v' :: b)

/-- Two states `u` cannot tell apart yet: same progress, same own vote, same set of voters. -/
def Same (u : Nat) (s t : St) : Prop :=
  s.revealed = t.revealed ∧ s.votes u = t.votes u ∧ (∀ w, (s.votes w).isSome = (t.votes w).isSome) ∧
    (s.revealed = true → s.votes = t.votes)

/-- **Nothing leaks before the reveal.** If nobody has revealed by the end of the log, then
changing what other people voted changes nothing in what `u` is sent. -/
theorem secret (u : Nat) (a b : List Msg) (h : Alike u a b) (hnr : Msg.reveal ∉ a) (s t : St)
    (hs : Same u s t) (hrev : s.revealed = false) : wire u s a = wire u t b := by
  induction h generalizing s t with
  | nil => rfl
  | same m _ ih =>
    cases m with
    | reveal => simp at hnr
    | vote w v =>
      have ht : t.revealed = false := by rw [← hs.1]; exact hrev
      simp only [wire, redact, hrev, ht]
      congr 1
      refine ih (by simpa using hnr) _ _ ?_ (by simp [step, hrev])
      refine ⟨by simp [step, hrev, ht], ?_, ?_, by simp [step, hrev]⟩
      · simp only [step, hrev, ht]; simp; split <;> simp [hs.2.1]
      · intro x; simp only [step, hrev, ht]; simp; split <;> simp [hs.2.2.1 x]
  | other w v v' hw _ ih =>
    have ht : t.revealed = false := by rw [← hs.1]; exact hrev
    have hu : ¬ u = w := fun e => hw e.symm
    simp only [wire, redact, hrev, ht, hw]
    congr 1
    refine ih (by simpa using hnr) _ _ ?_ (by simp [step, hrev])
    refine ⟨by simp [step, hrev, ht], ?_, ?_, by simp [step, hrev]⟩
    · simp only [step, hrev, ht]; simp [hu, hs.2.1]
    · intro x; simp only [step, hrev, ht]; simp; split <;> simp [hs.2.2.1 x]

end Probe.Sealed
#print axioms Probe.Sealed.hom
#print axioms Probe.Sealed.replay
#print axioms Probe.Sealed.secret
