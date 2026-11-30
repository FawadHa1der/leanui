module
public import LeanUI.Server.Page
public import LeanUI.Proofs.BootJson
import all LeanUI.Server.Page
/-!
# The boot script of a page (SPIKE)

`Page.render` writes `<script id="leanui-boot" type="application/json">{bootJson}</script>`.
For every page, whatever its flags, session id, endpoint and URLs are, `bootJson` holds no `<`:
it cannot close the script element or open a comment inside it.
-/
namespace LeanUI.Proofs.BootPage
open LeanUI.Server LeanUI.Proofs.BootJson
public section

theorem not_mem_intercalate (c : Char) (sep : String) (l : List String) (hs : c ∉ sep.toList)
    (hl : ∀ s ∈ l, c ∉ s.toList) : c ∉ (sep.intercalate l).toList := by
  induction l with
  | nil => simp [String.intercalate_nil]
  | cons t l ih =>
    cases l with
    | nil => simpa [String.intercalate_singleton] using hl t (List.mem_cons_self ..)
    | cons u l =>
      rw [String.intercalate_cons_cons]
      simp only [String.toList_append, List.mem_append, not_or]
      exact ⟨⟨hl t (List.mem_cons_self ..), hs⟩, ih (fun s hs' => hl s (List.mem_cons_of_mem _ hs'))⟩

theorem jsonObject_no_lt (kvs : List (String × String)) (h : ∀ kv ∈ kvs, '<' ∉ kv.2.toList) :
    '<' ∉ (jsonObject kvs).toList := by
  unfold jsonObject
  simp only [String.toList_append, List.mem_append, not_or]
  refine ⟨⟨by decide, not_mem_intercalate _ _ _ (by decide) ?_⟩, by decide⟩
  intro s hs
  obtain ⟨⟨k, v⟩, hkv, rfl⟩ := List.mem_map.mp hs
  simp only [String.toList_append, List.mem_append, not_or]
  exact ⟨⟨jsonString_no_lt k, by decide⟩, h _ hkv⟩

/-- **The boot parameters cannot leave their script element**, for every page. -/
theorem bootJson_no_lt (p : Page) : '<' ∉ p.bootJson.toList := by
  unfold Page.bootJson
  apply jsonObject_no_lt
  intro kv hkv
  split at hkv
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hkv
    repeat' (rcases hkv with rfl | hkv)
    all_goals first
      | exact jsonString_no_lt _
      | (subst hkv; exact jsonString_no_lt _)

end
/-- info: 'LeanUI.Proofs.BootPage.bootJson_no_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms bootJson_no_lt
end LeanUI.Proofs.BootPage
