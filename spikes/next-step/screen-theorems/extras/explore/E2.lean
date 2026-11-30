module
public import LeanUI.Html
import all LeanUI.Html
public section
namespace LeanUI.Screen
variable {Msg : Type}

mutual
def nodes : Html Msg → List (Html Msg)
  | .text s => [.text s]
  | .elem ns tag attrs kids => .elem ns tag attrs kids :: (if isVoid tag then [] else nodesArr kids)
  | .lazy _ _ r => nodes (r ())
def nodesArr : Array (Html Msg) → List (Html Msg)
  | ⟨l⟩ => nodesList l
def nodesList : List (Html Msg) → List (Html Msg)
  | [] => []
  | k :: ks => nodes k ++ nodesList ks
end

example : isVoid "td" = false := by decide
example : isVoid "section" = false := by simp [isVoid]
example : isVoid "input" = true := by decide
example : isVoid "input" = true := by simp [isVoid]
example : (Attr.onClick (3 : Nat)) = .on "click" { decode := fun _ => some 3 } := rfl
end LeanUI.Screen
