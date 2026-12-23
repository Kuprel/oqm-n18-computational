import N18.Radial.ChartMidJetJoint

namespace N18.Radial.Fast.ShortProduct.Shortcuts

open Fused (full twice left right shift)
open DirectPath (Leaf Junction)

/-- Carry the prefix of the leaf index in the two natural-number arguments. -/
def point : Nat → Word → Nat → Nat → Option Leaf
  | 0,x,i,_ => some ⟨i,x.clamp⟩
  | n+1,x,i,d =>
    if full x then none else
    let y := twice x
    if left y then point n y i (d+d)
    else if right y then point n (shift y) (i+d) (d+d)
    else none

def whole : Nat → Word → Bool
  | 0,_ => true
  | _+1,x => full x

def border (suffix : Bool) : Nat → Word → Nat → Option Nat
  | 0,_,i => some i
  | n+1,x,i =>
    if full x then some i else
    let y := twice x
    if left y then
      if suffix then none else border suffix n y (i+1)
    else if right y then
      if suffix then border suffix n (shift y) (i+1) else none
    else if suffix then
      if whole n (shift y) then border suffix n y (i + (1+Edges.size n)) else none
    else if whole n y then border suffix n (shift y) (i + (1+Edges.size n)) else none

/-- At a fork descend its two boundary paths. No other subtrees
are needed by the fast enclosure lookup. -/
def edge : Nat → Word → Nat → Nat → Option Junction
  | 0,_,_,_ => none
  | n+1,x,i,d =>
    if full x then none else
    let y := twice x
    if left y then edge n y i (d+d)
    else if right y then edge n (shift y) (i+d) (d+d)
    else
      match border true n y 0, border false n (shift y) 0 with
      | some l,some r => some ⟨i+d,l,r⟩
      | _,_ => none

end N18.Radial.Fast.ShortProduct.Shortcuts
