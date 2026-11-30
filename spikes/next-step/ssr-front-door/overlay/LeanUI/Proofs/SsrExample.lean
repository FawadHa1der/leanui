module
public import LeanUI.Render
public import LeanUI.Proofs.Ssr
/-! SPIKE: the theorem is not vacuous. One concrete view is `Ok` (checked by the kernel), with an
attribute value and a text that try to break out; and the axioms of every headline theorem. -/
namespace LeanUI.Proofs.SsrExample
open LeanUI LeanUI.Proofs.Ssr LeanUI.Proofs.RenderSpec LeanUI.Proofs.Tokenizer
@[expose] public section

def attack : Html Unit :=
  .elem .html "div" #[.attr "title" "\"><script>alert(1)</script>", .prop "hidden" (.bool true)]
    #[.text "</div><img src=x onerror=alert(2)>", .elem .html "br" #[] #[], .text ""]

theorem attack_ok : Ok attack := by
  unfold attack
  refine .elem _ _ _ _ (by decide) (by decide) ?_ ?_ ?_
  · intro u hu
    have : units (#[.attr "title" "\"><script>alert(1)</script>", .prop "hidden" (.bool true)] : Array (Attr Unit)) =
        [.quoted "title" "\"><script>alert(1)</script>", .bare "hidden"] := by
      simp [units, unitAt, later, isAttrNamed, isPropNamed, List.range']
    rw [this] at hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact ⟨by decide, by decide⟩
    · exact (by decide : attrNameOk "hidden" = true)
  · have : units (#[.attr "title" "\"><script>alert(1)</script>", .prop "hidden" (.bool true)] : Array (Attr Unit)) =
        [.quoted "title" "\"><script>alert(1)</script>", .bare "hidden"] := by
      simp [units, unitAt, later, isAttrNamed, isPropNamed, List.range']
    rw [this]
    decide
  · intro _ k hk
    simp only [Array.mem_def, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl
    · exact .text _ (by decide)
    · exact .elem _ _ _ _ (by decide) (by decide) (by simp [units]) (by simp [units]) (fun _ k hk => absurd hk (by simp))
    · exact .text _ (by decide)

/-- The browser-side reading of the attack view's rendering, by the theorem (not by running the
tokenizer): exactly one `div` start tag carrying the two attributes, the text as characters, one
`br`, the empty-text marker, one `div` end tag. In particular no `script` and no `img` token. -/
theorem attack_tokens : tokenize attack.render.toList = toks attack := tokenize_render attack attack_ok

end
/-- info: 'LeanUI.Proofs.SsrExample.attack_tokens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms attack_tokens

end LeanUI.Proofs.SsrExample
