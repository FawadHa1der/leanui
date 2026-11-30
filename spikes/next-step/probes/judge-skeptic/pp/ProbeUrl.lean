module
import all LeanUI.Server.Url
import Std.Do
import Std.Tactic.Do
/-! Probe: "no traversal" for the real `Url.segments`. -/
namespace LeanUI.Proofs.Probe
open LeanUI.Server Std.Do

/-- A segment the static file server may join onto its root. -/
abbrev GoodSeg (s : String) : Prop :=
  s ≠ ".." ∧ s ≠ "." ∧ s ≠ "" ∧ s.any (fun c => c == '\x00' || c == '\\' || c == ':') = false

set_option mvcgen.warning false in
theorem segments_spec (raw : String) :
    ⦃⌜True⌝⦄ Url.segments raw ⦃post⟨fun segs => ⌜∀ s ∈ segs, GoodSeg s⌝, fun _ => ⌜True⌝⟩⦄ := by
  unfold Url.segments
  simp only [ExceptT.bind_throw]
  mvcgen invariants
    · post⟨fun ⟨_, out⟩ => ⌜∀ s ∈ out, GoodSeg s⌝, fun _ => ⌜True⌝⟩
    · post⟨fun ⟨_, out⟩ => ⌜∀ s ∈ out, GoodSeg s⌝, fun _ => ⌜True⌝⟩
  all_goals (try (simp_all; done))
  case vc12 =>
    rename_i hE hDD hBad hInv
    intro s hs
    rcases Array.mem_push.mp hs with h | h
    · exact hInv s h
    · subst h
      refine ⟨by simpa using hDD, ?_, ?_, by simpa using hBad⟩
      · intro h; simp [h] at hE
      · intro h; simp [h] at hE
  all_goals first
    | exact (Id : Type → Type)
    | exact PostShape.pure
    | exact inferInstance

/-- Every segment `Url.segments` accepts is a plain name: never `..`, `.`, empty, and without
NUL, backslash or colon. -/
theorem segments_good (raw : String) (segs : Array String) (h : Url.segments raw = .ok segs) :
    ∀ s ∈ segs, GoodSeg s := by
  have := Except.of_wp_eq h (fun r => match r with | .ok segs => ∀ s ∈ segs, GoodSeg s | .error _ => True)
  apply this
  have hs := segments_spec raw
  simpa [Triple] using hs

#print axioms segments_good
end LeanUI.Proofs.Probe
