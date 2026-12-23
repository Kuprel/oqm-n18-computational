import N18.Radial.ChartFirstMotionField

namespace N18.Radial.Fast.ShortProduct.Bolt

@[inline] def neg (i : Int64) := decide (i < (0:UInt64).toInt64)

@[inline] def unsigned (i : Int64) := (if neg i then -i else i).toUInt64

@[inline] def light (a : Int64) :=
  decide ((13835058055282163712:UInt64).toInt64 < a) &&
    decide (a < (4611686018427387904:UInt64).toInt64)

@[inline] def usable (x : Word) := x.raw.isNone && light x.lo && light x.hi

@[inline] def nearby (x : Word) :=
  x.raw.isNone && decide ((18446462598732840960:UInt64).toInt64 ≤ x.lo) &&
    decide (x.lo ≤ x.hi) && decide (x.hi ≤ (281474976710656:UInt64).toInt64)

@[inline] def floor (x y : Int64) :=
  let a := unsigned x
  let b := unsigned y
  let t := quotient a b
  if neg x != neg y then
    -(if a*b % 2199023255552 == 0 then t else t+1).toInt64
  else t.toInt64

@[noinline] def minimum (a b c d : Int64) :=
  let z := (0:UInt64).toInt64
  if z ≤ a then
    if z ≤ c then floor a c else floor b c
  else if b ≤ z then
    if d ≤ z then floor b d else floor a d
  else if z ≤ c then floor a d
  else if d ≤ z then floor b c
  else min (floor a d) (floor b c)

def mul (x y : Word) : Word :=
  if nearby x && nearby y then
    ⟨minimum x.lo x.hi y.lo y.hi,-minimum (-x.hi) (-x.lo) y.lo y.hi,none⟩
  else x.prod y

end N18.Radial.Fast.ShortProduct.Bolt

namespace N18.Radial.Fast.Word

open ShortProduct

def sumB (x y : Word) : Word :=
  if Bolt.usable x && Bolt.usable y then ⟨x.lo+y.lo,x.hi+y.hi,none⟩
  else x.add y

def oppB (x : Word) : Word :=
  if Bolt.usable x then ⟨-x.hi,-x.lo,none⟩
  else x.opp

def subB (x y : Word) := x.sumB y.oppB

end N18.Radial.Fast.Word
