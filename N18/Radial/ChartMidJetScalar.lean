import N18.Radial.ChartFirstJetCache

namespace N18.Radial.Fast.ShortProduct.Lanes

/-- Divide by the fixed-point scale with signed arithmetic shifts only.
    All intermediate values fit for inputs of magnitude at most 2^48. -/
@[inline] def high24 (x : Int64) := x >>> (24:UInt64).toInt64

@[inline] def low24 (x : Int64) := x - high24 x * (16777216:UInt64).toInt64

@[inline] def floor (x y : Int64) :=
  let a := high24 x
  let b := low24 x
  let c := high24 y
  let d := low24 y
  a*c*(128:UInt64).toInt64 + ((a*d + c*b + high24 (b*d)) >>> (17:UInt64).toInt64)

@[noinline] def minimum (a b c d : Int64) :=
  let z := (0:UInt64).toInt64
  if z ≤ a then
    if z ≤ c then floor a c else floor b c
  else if b ≤ z then
    if d ≤ z then floor b d else floor a d
  else if z ≤ c then floor a d
  else if d ≤ z then floor b c
  else min (floor a d) (floor b c)

def mul (x y : Word) :=
  if Bolt.nearby x && Bolt.nearby y then
    ⟨minimum x.lo x.hi y.lo y.hi,-minimum (-x.hi) (-x.lo) y.lo y.hi,none⟩
  else x.prod y

def acc (a x y : Word) :=
  if Bolt.nearby x && Bolt.nearby y then
    Fused.addPair a (minimum x.lo x.hi y.lo y.hi) (-minimum (-x.hi) (-x.lo) y.lo y.hi)
  else a.sumB (x.prod y)

def interpolate (u : Ends) (x y : Word) :=
  acc (mul u.p x) u.q y

end N18.Radial.Fast.ShortProduct.Lanes
