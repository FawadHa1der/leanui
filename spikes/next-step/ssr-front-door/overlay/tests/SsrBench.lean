import LeanUI
import LeanUI.Testing.Gen
/-! SPIKE: server-rendering time and output hash, for comparing builds of `Html.renderInto`. -/
open LeanUI LeanUI.Testing

def fnv (s : String) : UInt64 := s.toUTF8.foldl (init := 14695981039346656037) fun h b => (h ^^^ b.toUInt64) * 1099511628211

def timeMin (reps : Nat) (f : Unit → String) : IO (Float × UInt64 × Nat) := do
  let mut best : Nat := 0
  let mut h : UInt64 := 0
  let mut bytes := 0
  for i in [0:reps] do
    let t0 ← IO.monoNanosNow
    let s ← IO.lazyPure f
    let t1 ← IO.monoNanosNow
    if i == 0 || t1 - t0 < best then best := t1 - t0
    h := fnv s; bytes := s.utf8ByteSize
  return (best.toFloat / 1e6, h, bytes)

def main (args : List String) : IO Unit := do
  let reps := (args[0]? >>= String.toNat?).getD 30
  -- 1: 10k keyed rows
  let rowsT := rows (Array.range 10000)
  let rowsV := rowsT.toHtml'
  -- 2: 400 random trees (the generator of the ssr suite), rendered one after another
  let trees : Array (Html String) := (Array.range 400).map fun i =>
    let cfg : Config := if i % 4 == 2 then { hazards := true } else if i % 4 == 3 then Config.chaos else {}
    ((genTree cfg).run' (Rng.ofCase 2026 i)).1.toHtml'
  -- 3: attribute-heavy rows: 5000 elements with 6 attributes and escaped text
  let attrV : Html String := el "div" #[] ((Array.range 5000).map fun i =>
    el "a" #[.attr "class" "row item", .attr "href" s!"/x/{i}?a=1&b=2", .attr "title" "a \"quoted\" <title>",
             .attr "data-i" (toString i), .prop "value" (.str "v"), .prop "checked" (.bool (i % 2 == 0))]
      #[text s!"row {i} <&> ", el "b" #[] #[text "bold"], text "", text "tail"])
  for (name, f) in [("10k rows", fun (_ : Unit) => rowsV.render),
                    ("400 random trees", fun _ => trees.foldl (fun acc v => v.renderInto acc) ""),
                    ("5000 attribute-heavy rows", fun _ => attrV.render)] do
    let (ms, h, bytes) ← timeMin reps f
    IO.println s!"{name}: {ms} ms min of {reps}, {bytes} bytes, fnv {h}"
