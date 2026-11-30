import TodoMVC
import Roster
import RosterProofs
open LeanUI

namespace LeanUI.Screen
variable {Msg : Type}

/-- What a screen is made of, in document order, lazies forced. -/
inductive Item (Msg : Type) where
  | text (s : String)
  | elem (tag : String) (attrs : Array (Attr Msg))

mutual
def flat : Html Msg → List (Item Msg)
  | .text s => [.text s]
  | .elem _ tag attrs kids => .elem tag attrs :: flatArr kids
  | .lazy _ _ r => flat (r ())
def flatArr : Array (Html Msg) → List (Item Msg)
  | ⟨l⟩ => flatList l
def flatList : List (Html Msg) → List (Item Msg)
  | [] => []
  | k :: ks => flat k ++ flatList ks
end

#print axioms flat

def attrOf (name : String) (attrs : Array (Attr Msg)) : Option String :=
  attrs.findSome? fun | .attr n v => if n == name then some v else none | _ => none

/-- The root element's attribute. -/
def rootAttr (name : String) : Html Msg → Option String
  | .elem _ _ attrs _ => attrOf name attrs
  | _ => none

def kids : Html Msg → Array (Html Msg)
  | .elem _ _ _ ks => ks
  | _ => #[]

def texts (h : Html Msg) : List String := (flat h).filterMap fun | .text s => some s | _ => none

end LeanUI.Screen

open LeanUI.Screen

-- what does the JSX expand to?
set_option pp.proofs false in
#print Roster.resultView
