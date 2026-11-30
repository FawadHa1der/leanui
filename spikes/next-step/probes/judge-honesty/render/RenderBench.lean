import LeanUI
import Bench
import Site
open LeanUI

/-! Judge probe: can `Html.renderInto` keep its production shape (Array.map force, Array.foldl with
a pair, one thunk run per lazy child) and still be a total, kernel-visible definition?
Measure: a structural `rank`; the renderer itself is well-founded recursion on it. -/
namespace Probe
variable {Msg : Type}

mutual
def rank : Html Msg → Nat
  | .text _ => 0
  | .elem _ _ _ kids => 1 + rankArr kids
  | .lazy _ _ r => 1 + rank (r ())
termination_by structural v => v
def rankArr : Array (Html Msg) → Nat
  | ⟨l⟩ => rankList l
termination_by structural a => a
def rankList : List (Html Msg) → Nat
  | [] => 0
  | k :: ks => rank k + rankList ks
termination_by structural l => l
end

/-- `Html.force`, total. -/
def forceT : Html Msg → Html Msg
  | .lazy _ _ r => forceT (r ())
  | .text s => .text s
  | .elem ns tag attrs kids => .elem ns tag attrs kids
termination_by structural v => v

theorem rank_forceT (h : Html Msg) : rank (forceT h) ≤ rank h := by
  fun_induction forceT h with
  | case1 _ _ r ih => simp only [rank]; omega
  | case2 => exact Nat.le_refl _
  | case3 => exact Nat.le_refl _

theorem rank_mem_list (l : List (Html Msg)) (k : Html Msg) (h : k ∈ l) : rank k ≤ rankList l := by
  induction l with
  | nil => cases h
  | cons a as ih =>
    simp only [rankList]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

theorem rank_kid (ns : Ns) (tag : String) (attrs : Array (Attr Msg)) (kids : Array (Html Msg))
    (k : Html Msg) (h : k ∈ kids.map forceT) : rank k < rank (.elem ns tag attrs kids) := by
  obtain ⟨k', hk', rfl⟩ := Array.mem_map.mp h
  have h1 := rank_forceT k'
  have h2 := rank_mem_list kids.toList k' (by simpa using hk')
  cases kids with | mk l =>
  simp only [rank, rankArr] at *
  omega

/-- copy of the private `renderAttrs` of LeanUI/Render.lean -/
def renderAttrs (acc : String) (attrs : Array (Attr Msg)) : String := Id.run do
  let mut acc := acc
  for h : i in [0:attrs.size] do
    let later (p : Attr Msg → Bool) : Bool := Id.run do
      for j in [i + 1:attrs.size] do
        if p attrs[j]! then return true
      return false
    match attrs[i] with
    | .attr n v =>
      if !later (fun | .attr m _ => m == n | _ => false) then
        acc := escapeHtml true (acc ++ " " ++ n ++ "=\"") v ++ "\""
    | .prop n v =>
      if !later (fun | .prop m _ => m == n | _ => false) && !attrs.any (fun | .attr m _ => m == n | _ => false) then
        match v with
        | .str x => acc := escapeHtml true (acc ++ " " ++ n ++ "=\"") x ++ "\""
        | .bool true => acc := acc ++ " " ++ n
        | .bool false => pure ()
        | .num x => acc := acc ++ " " ++ n ++ "=\"" ++ toString x ++ "\""
    | _ => pure ()
  return acc

/-- The production `Html.renderInto`, same shape, total. -/
def renderIntoT (acc : String) (h : Html Msg) : String :=
  match h with
  | .text "" => acc ++ "<!--t-->"
  | .text s => escapeHtml false acc s
  | .lazy _ _ r => renderIntoT acc (r ())
  | .elem _ tag attrs kids =>
    let acc := renderAttrs (acc ++ "<" ++ tag) attrs ++ ">"
    if isVoid tag then acc
    else
      let kids := kids.map forceT
      let acc := match kids[0]? with
        | some (Html.text s) => if s.startsWith "\n" && lfDroppingElements.contains tag then acc ++ "\n" else acc
        | _ => acc
      let (acc, _) := kids.attach.foldl (init := (acc, false)) fun (acc, prevText) ⟨k, _hk⟩ =>
        let isText := match k with | Html.text _ => true | _ => false
        let acc := if prevText && isText then acc ++ "<!--|-->" else acc
        (renderIntoT acc k, isText)
      acc ++ "</" ++ tag ++ ">"
termination_by rank h
decreasing_by
  · simp only [rank]; omega
  · obtain ⟨⟨k', hk'⟩, _, rfl⟩ := Array.mem_map.mp _hk
    exact rank_kid _ _ _ _ _ (Array.mem_map.mpr ⟨k', hk', rfl⟩)

end Probe


@[noinline] def prodRender {Msg : Type} (v : Html Msg) (i : Nat) : String := v.renderInto (toString i)
@[noinline] def totalRender {Msg : Type} (v : Html Msg) (i : Nat) : String := Probe.renderIntoT (toString i) v

def timeMs (reps : Nat) (f : Nat → String) : IO Float := do
  let mut ts : Array Nat := #[]
  let sink ← IO.mkRef 0
  for i in [0:reps] do
    let t0 ← IO.monoNanosNow
    let s := f i
    sink.modify (· + s.utf8ByteSize)
    let t1 ← IO.monoNanosNow
    ts := ts.push (t1 - t0)
  if (← sink.get) == 0 then IO.println "empty"
  let sorted := ts.qsort (· < ·)
  return Float.ofNat sorted[sorted.size / 2]! / 1e6

def compare {Msg : Type} (name : String) (v : Html Msg) (reps : Nat) : IO Unit := do
  let a := v.render
  let b := Probe.renderIntoT "" v
  let mut ra : Array Float := #[]
  let mut rb : Array Float := #[]
  for _ in [0:7] do
    ra := ra.push (← timeMs reps (prodRender v))
    rb := rb.push (← timeMs reps (totalRender v))
  let med (xs : Array Float) : Float := (xs.qsort (· < ·))[xs.size / 2]!
  IO.println s!"{name}: bytes {a.utf8ByteSize}, identical {a == b}, production {med ra} ms, total version {med rb} ms, ratio {med rb / med ra}"

def main : IO Unit := do
  let m0 := (Bench.program.init "").1
  let m1 := (Bench.program.update .run m0).1
  compare "bench page, 1,000 lazy rows" (Bench.program.view m1) 41
  let m10 := (Bench.program.update .runLots m0).1
  compare "bench page, 10,000 lazy rows" (Bench.program.view m10) 11
  for url in ["/", "/examples", "/benchmarks", "/nope"] do
    compare s!"site {url}" (Site.program.view (Site.program.init url).1) 2001
