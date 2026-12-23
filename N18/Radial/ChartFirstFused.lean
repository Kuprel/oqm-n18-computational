import N18.Radial.ChartFirstBoltField

namespace N18.Radial.Fast.ShortProduct.Fused

@[inline] def addPair (a : Word) (l h : Int64) : Word :=
  if Bolt.usable a && (Bolt.light l && Bolt.light h) then
    ⟨a.lo+l,a.hi+h,none⟩
  else a.add ⟨l,h,none⟩

/-- Avoid an intermediate interval when a product is immediately added. -/
def acc (a x y : Word) :=
  if Bolt.nearby x && Bolt.nearby y then
    addPair a (Bolt.minimum x.lo x.hi y.lo y.hi) (-Bolt.minimum (-x.hi) (-x.lo) y.lo y.hi)
  else a.sumB (x.prod y)

@[inline] def fixed (x : Word) :=
  let z := (0:UInt64).toInt64
  Bolt.nearby x && decide (z ≤ x.lo) && decide (-x.hi < z) && decide (-x.lo ≤ z)

def descend (x : Word) : List Word → Word
  | [] => Word.zero
  | a::p =>
    let y := descend x p
    let z := (0:UInt64).toInt64
    if Bolt.nearby y then
      let l := Bolt.floor (if z ≤ y.lo then x.lo else x.hi) y.lo
      let h := -Bolt.floor (if y.hi ≤ z then -x.lo else -x.hi) y.hi
      addPair a l h
    else a.sumB (x.prod y)

def eval (x : Word) (p : List Word) :=
  if fixed x then descend x p else Bolt.eval x p

@[inline] def twice (x : Word) :=
  if Bolt.usable x then
    Word.mk (min (x.lo+x.lo) (x.hi+x.hi)) (max (x.lo+x.lo) (x.hi+x.hi)) none
  else x.two

@[inline] def shift (x : Word) :=
  let u := -(2199023255552:UInt64).toInt64
  if Bolt.usable x then Word.mk (x.lo+u) (x.hi+u) none else x.sub Word.one

@[inline] def full (x : Word) :=
  if x.raw.isNone then x.lo ≤ (0:UInt64).toInt64 && (2199023255552:UInt64).toInt64 ≤ x.hi
  else x.a ≤ 0 && Word.unit ≤ x.b

@[inline] def left (x : Word) :=
  if x.raw.isNone then decide (x.hi ≤ (2199023255552:UInt64).toInt64) else decide (x.b ≤ Word.unit)

@[inline] def right (x : Word) :=
  if x.raw.isNone then decide ((2199023255552:UInt64).toInt64 ≤ x.lo) else decide (Word.unit ≤ x.a)

def path : Nat → Word → Route
  | 0,x => .stop x
  | n+1,x =>
    if full x then .full x else
    let y := twice x
    if left y then .left x (path n y)
    else if right y then .right x (path n (shift y))
    else .both x (path n y) (path n (shift y))

def scan (x : Word) : Scan :=
  if 0 ≤ x.a then .right (path 11 x)
  else if x.b ≤ 0 then .left (path 11 x.oppB)
  else .both (path 11 x) (path 11 x.oppB)

end N18.Radial.Fast.ShortProduct.Fused
