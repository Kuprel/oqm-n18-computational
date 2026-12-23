import N18.Radial.ChartMidPitch

namespace N18.Radial.Fast.ShortProduct.Trunk

open DirectPath (Leaf Junction)
open Fused (full left right)

@[inline] def low (l h : Int64) := min (l+l) (h+h)
@[inline] def high (l h : Int64) := max (l+l) (h+h)
@[inline] def tail (a : Int64) := a + (-(2199023255552:UInt64).toInt64)
@[inline] def light (l h : Int64) := Bolt.light l && Bolt.light h
@[inline] def safe (l h : Int64) := light l h && light (low l h) (high l h)
@[inline] def word (l h : Int64) := Word.mk l h none

def point : Nat → Int64 → Int64 → Nat → Nat → Option Leaf
  | 0,l,h,i,_ => some ⟨i,(word l h).clamp⟩
  | n+1,l,h,i,d =>
    if safe l h then
      if full (word l h) then none else
      let a := low l h
      let b := high l h
      if left (word a b) then point n a b i (d+d)
      else if right (word a b) then point n (tail a) (tail b) (i+d) (d+d)
      else none
    else Shortcuts.point (n+1) (word l h) i d

def border (suffix : Bool) : Nat → Int64 → Int64 → Nat → Option Nat
  | 0,_,_,i => some i
  | n+1,l,h,i =>
    if safe l h then
      if full (word l h) then some i else
      let a := low l h
      let b := high l h
      if left (word a b) then
        if suffix then none else border suffix n a b (i+1)
      else if right (word a b) then
        if suffix then border suffix n (tail a) (tail b) (i+1) else none
      else if suffix then
        if Shortcuts.whole n (word (tail a) (tail b)) then border suffix n a b (i+(1+Edges.size n))
        else none
      else if Shortcuts.whole n (word a b) then
        border suffix n (tail a) (tail b) (i+(1+Edges.size n))
      else none
    else Shortcuts.border suffix (n+1) (word l h) i

def edge : Nat → Int64 → Int64 → Nat → Nat → Option Junction
  | 0,_,_,_,_ => none
  | n+1,l,h,i,d =>
    if safe l h then
      if full (word l h) then none else
      let a := low l h
      let b := high l h
      if left (word a b) then edge n a b i (d+d)
      else if right (word a b) then edge n (tail a) (tail b) (i+d) (d+d)
      else
        match border true n a b 0, border false n (tail a) (tail b) 0 with
        | some x,some y => some ⟨i+d,x,y⟩
        | _,_ => none
    else Shortcuts.edge (n+1) (word l h) i d

def locate (x : Word) :=
  if x.raw.isNone then point 11 x.lo x.hi 0 1 else Shortcuts.point 11 x 0 1

def fork (x : Word) :=
  if x.raw.isNone then edge 11 x.lo x.hi 0 1 else Shortcuts.edge 11 x 0 1

end N18.Radial.Fast.ShortProduct.Trunk
