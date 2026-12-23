import N18.Radial.ChartMidShopField

namespace N18.Radial.Fast.ShortProduct.ShortHorner

open Couplet (Chain Book component Catalog orient)
open DirectPath (Leaf)

@[inline] def tight (a b : Int64) :=
  decide ((18446744073705357313:UInt64).toInt64 ≤ a) && decide (a ≤ b) &&
    decide (b ≤ (4194303:UInt64).toInt64)

@[inline] def bounded (x : @& Word) :=
  decide ((0:UInt64).toInt64 ≤ x.lo) && decide (x.lo ≤ x.hi) &&
    decide (x.hi ≤ (2199023255552:UInt64).toInt64)

@[inline] def step (x y : Int64) := (x*y) >>> (41:UInt64).toInt64

/-- The first Horner coefficients of a narrow leaf are small. Switch
    to the wide recurrence at the first input exceeding the short range. -/
def loop (u v a b c d : Int64) (q : @& Chain) : Option (Word × Word) :=
  match q with
  | .stop => some (⟨a,b,none⟩,⟨c,d,none⟩)
  | .step m n r s p =>
    if tight a b && tight c d then
      let z := (0:UInt64).toInt64
      let aa := step (if z ≤ a then u else v) a
      let bb := -step (if b ≤ z then -u else -v) b
      let cc := step (if z ≤ c then u else v) c
      let dd := -step (if d ≤ z then -u else -v) d
      loop u v (m+aa) (n+bb) (r+cc) (s+dd) p
    else Stem.loop u v a b c d q

def run (p : @& Chain) (x : @& Word) :=
  if bounded x then
    match p with
    | .stop => Couplet.run p x
    | .step a b c d q => loop x.lo x.hi a b c d q
  else Stem.run p x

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

end N18.Radial.Fast.ShortProduct.ShortHorner
