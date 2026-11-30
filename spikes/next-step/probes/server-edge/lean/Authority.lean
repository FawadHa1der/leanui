/-!
Probe: the "one writer, many replicas" protocol of the Room experiment, as a transition system.
The authority holds the accepted log. A client holds a state and the number of log entries it has
applied. A client's submission is accepted only if the client is up to date (the 409 rule).
Generic in the program: `update` is any function, `init` any state.
-/
namespace Authority
variable {σ μ : Type}

def run (update : σ → μ → σ) (init : σ) (log : List μ) : σ := log.foldl update init

structure Client (σ : Type) where
  state : σ
  n : Nat

structure Sys (σ μ : Type) where
  log : List μ
  clients : List (Client σ)

/-- One step of the system. `submit`: an up-to-date client's message is appended (accepted).
A stale submission changes nothing, so it needs no rule. `pull`: a client applies the next entry. -/
inductive Step (update : σ → μ → σ) : Sys σ μ → Sys σ μ → Prop
  | submit (s : Sys σ μ) (c : Client σ) (m : μ) (hc : c ∈ s.clients) (hup : c.n = s.log.length) :
      Step update s { s with log := s.log ++ [m] }
  | pull (s : Sys σ μ) (i : Nat) (c : Client σ) (m : μ) (hi : s.clients[i]? = some c) (hm : s.log[c.n]? = some m) :
      Step update s { s with clients := s.clients.set i { state := update c.state m, n := c.n + 1 } }

/-- Every client shows the state of a prefix of the accepted log. -/
def Good (update : σ → μ → σ) (init : σ) (s : Sys σ μ) : Prop :=
  ∀ c ∈ s.clients, c.n ≤ s.log.length ∧ c.state = run update init (s.log.take c.n)

theorem run_snoc (update : σ → μ → σ) (init : σ) (log : List μ) (m : μ) :
    run update init (log ++ [m]) = update (run update init log) m := by
  simp [run, List.foldl_append]

theorem step_good (update : σ → μ → σ) (init : σ) {s s' : Sys σ μ}
    (h : Good update init s) (st : Step update s s') : Good update init s' := by
  cases st with
  | submit c m hc hup =>
    intro d hd
    have ⟨h1, h2⟩ := h d hd
    refine ⟨by simp; omega, ?_⟩
    simp only
    rw [List.take_append_of_le_length h1]; exact h2
  | pull i c m hi hm =>
    intro d hd
    simp only at hd ⊢
    rcases List.mem_or_eq_of_mem_set hd with hd | rfl
    · exact h d hd
    · have hc : c ∈ s.clients := List.mem_of_getElem? hi
      have ⟨h1, h2⟩ := h c hc
      have hlt : c.n < s.log.length := by
        rcases List.getElem?_eq_some_iff.mp hm with ⟨hlt, _⟩; exact hlt
      refine ⟨hlt, ?_⟩
      simp only
      have : s.log.take (c.n + 1) = s.log.take c.n ++ [m] := by
        rw [List.take_add_one, hm]; rfl
      rw [this, run_snoc, ← h2]

inductive Reach (update : σ → μ → σ) : Sys σ μ → Sys σ μ → Prop
  | refl (s) : Reach update s s
  | step {s t u} : Reach update s t → Step update t u → Reach update s u

/-- From a start where every client holds `init`, every reachable system is `Good`. -/
theorem reach_good (update : σ → μ → σ) (init : σ) (k : Nat) {s : Sys σ μ}
    (r : Reach update { log := [], clients := List.replicate k { state := init, n := 0 } } s) :
    Good update init s := by
  induction r with
  | refl => intro c hc; rw [List.mem_replicate] at hc; rcases hc with ⟨_, rfl⟩; exact ⟨Nat.le_refl _, rfl⟩
  | step _ st ih => exact step_good update init ih st

/-- An invariant of the program holds on every screen, stale ones included. -/
theorem client_inv (update : σ → μ → σ) (init : σ) (P : σ → Prop) (h0 : P init)
    (hstep : ∀ s m, P s → P (update s m)) {s : Sys σ μ} (g : Good update init s) :
    ∀ c ∈ s.clients, P c.state := by
  have all : ∀ log : List μ, P (run update init log) := by
    intro log
    suffices ∀ st, P st → P (log.foldl update st) from this init h0
    induction log with
    | nil => intro st h; exact h
    | cons m rest ih => intro st h; exact ih _ (hstep st m h)
  intro c hc; rw [(g c hc).2]; exact all _

/-- Clients that have applied the whole log agree with each other and with the authority. -/
theorem caught_up_agree (update : σ → μ → σ) (init : σ) {s : Sys σ μ} (g : Good update init s)
    (c : Client σ) (hc : c ∈ s.clients) (hn : c.n = s.log.length) :
    c.state = run update init s.log := by
  have := (g c hc).2; rw [hn, List.take_length] at this; exact this

/-- info: 'Authority.reach_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reach_good
#print axioms client_inv
#print axioms caught_up_agree
end Authority
