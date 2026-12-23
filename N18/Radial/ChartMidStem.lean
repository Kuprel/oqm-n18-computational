import N18.Radial.ChartMidTrunkField

namespace N18.Radial.Fast.ShortProduct.Stem

open Couplet (Chain Book component Catalog orient)
open DirectPath (Leaf)

/-- Only the four incoming endpoints need a range test.
    The fixed multiplier and the admissible range bound the products. -/
def loop (u v a b c d : Int64) (q : @& Chain) : Option (Word × Word) :=
  match q with
  | .stop => some (⟨a,b,none⟩,⟨c,d,none⟩)
  | .step m n r s p =>
    if Compact.acceptable a b && Compact.acceptable c d then
      let z := (0:UInt64).toInt64
      let aa := Lanes.floor (if z ≤ a then u else v) a
      let bb := -Lanes.floor (if b ≤ z then -u else -v) b
      let cc := Lanes.floor (if z ≤ c then u else v) c
      let dd := -Lanes.floor (if d ≤ z then -u else -v) d
      loop u v (m+aa) (n+bb) (r+cc) (s+dd) p
    else none

def run (p : @& Chain) (x : @& Word) :=
  match p with
  | .stop => Couplet.run p x
  | .step a b c d q => loop x.lo x.hi a b c d q

def attempt (z : @& Book) (neg : Bool) (k : @& Option Leaf) : Option (Word × Word) :=
  match k with
  | none => none
  | some e =>
    if h : e.key < 2048 then
      if Fused.fixed e.point then
        match (component z neg).get ⟨e.key,h⟩ with
        | some p => run p e.point
        | none => none
      else none
    else none

def pair (v : @& Duo) (a : @& Horner.Map) (l : @& Lookup) (neg : Bool)
    (r : @& Thunk Route) (k : @& Option Leaf) (z : @& Book) :=
  match attempt z neg k with
  | none => Shortcuts.pair v a l neg r k
  | some (x,y) => Blend.blend l (orient neg v.base x) (orient neg v.dest y)

def value (l : @& Lookup) (neg : Bool) (r : @& Thunk Route) (k : @& Option Leaf)
    (z u : @& Word) (s : @& Catalog) :=
  let a := s.material.origin
  let b := pair a.source.base.val a.book.base l neg r k s.blocks.base
  let p := pair a.source.lat.val a.book.lat l neg r k s.blocks.lat
  let w := pair a.source.axis.val a.book.axis l neg r k s.blocks.axis
  Fused.acc (Fused.acc b z p) u w

end N18.Radial.Fast.ShortProduct.Stem
