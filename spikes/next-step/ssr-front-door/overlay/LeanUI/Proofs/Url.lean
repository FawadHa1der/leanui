module
public import LeanUI.Server.Url
public import LeanUI.Server.Http
import all LeanUI.Server.Url
import all LeanUI.Server.Http
import Std.Do
import Std.Tactic.Do
/-!
# The request-path gate (SPIKE; `segments_good` comes from the earlier probe)

`Url.segments` is the only way a request path becomes file-system path segments. Every segment it
accepts is a plain name. This covers the pure gate only: symbolic links and the file system stay
with the run-time `confined` check of `Static.serve`.
-/
namespace LeanUI.Proofs.Url
open LeanUI.Server Std.Do

@[expose] public section
/-- A segment the static file server may join onto its root: not `..`, not `.`, not empty, and
without NUL, backslash, colon or slash. -/
abbrev GoodSeg (s : String) : Prop :=
  s ≠ ".." ∧ s ≠ "." ∧ s ≠ "" ∧ s.any (fun c => c == '\x00' || c == '\\' || c == ':' || c == '/') = false
end

set_option mvcgen.warning false in
theorem segments_spec (raw : String) :
    ⦃⌜True⌝⦄ Url.segments raw ⦃post⟨fun segs => ⌜∀ s ∈ segs, GoodSeg s⌝, fun _ => ⌜True⌝⟩⦄ := by
  unfold Url.segments
  -- (no lemma fires, but the `simp only` pass itself reshapes the `do` block for `mvcgen`:
  -- without this line the verification conditions come out differently and the proof breaks)
  set_option linter.unusedSimpArgs false in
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

public section

/-- Every segment `Url.segments` accepts is a plain name. -/
theorem segments_good (raw : String) (segs : Array String) (h : Url.segments raw = .ok segs) :
    ∀ s ∈ segs, GoodSeg s := by
  have := Except.of_wp_eq h (fun r => match r with | .ok segs => ∀ s ∈ segs, GoodSeg s | .error _ => True)
  apply this
  have hs := segments_spec raw
  simpa [Triple] using hs

/-- What a handler below a mount point sees (`Req.rest`, which `Static.serve` joins onto its
root) holds only plain names, for every request built from a request target. -/
theorem rest_good (method target : String) (headers : Array (String × String)) (body : ByteArray)
    (consumed : Nat) :
    ∀ s ∈ ({ Req.ofTarget method target headers body with consumed := consumed } : Req).rest, GoodSeg s := by
  intro s hs
  unfold Req.rest Req.ofTarget at hs
  simp only at hs
  split at hs
  · rename_i segs heq
    have hmem : s ∈ segs := by
      have := Array.mem_toList_iff.mpr hs
      rw [Array.toList_extract, List.extract_eq_drop_take'] at this
      exact Array.mem_toList_iff.mp (List.mem_of_mem_take (List.mem_of_mem_drop this))
    exact segments_good _ segs heq s hmem
  · simp at hs

end

/-- info: 'LeanUI.Proofs.Url.segments_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms segments_good
/-- info: 'LeanUI.Proofs.Url.rest_good' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms rest_good
end LeanUI.Proofs.Url
