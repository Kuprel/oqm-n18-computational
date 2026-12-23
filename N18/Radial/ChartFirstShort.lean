import N18.Radial.ChartFirstLocked

namespace N18.Radial.Fast.ShortProduct

/-- A direct path for ordered intervals with both endpoints in [-128,128].
The ordinary product remains available for all other operands. -/
@[inline] def nearby (x : Word) :=
  x.raw.isNone && decide (-281474976710656 ≤ x.lo) && decide (x.lo ≤ x.hi) &&
    decide (x.hi ≤ 281474976710656)

@[noinline] def floor (x y : Int64) :=
  let a := absWord x
  let b := absWord y
  let t := quotient a b
  if decide (x < 0) != decide (y < 0) then
    -(if a*b % 2199023255552 == 0 then t else t+1).toInt64
  else t.toInt64

def minimum (a b c d : Int64) :=
  if 0 ≤ a then
    if 0 ≤ c then floor a c else floor b c
  else if b ≤ 0 then
    if d ≤ 0 then floor b d else floor a d
  else if 0 ≤ c then floor a d
  else if d ≤ 0 then floor b c
  else min (floor a d) (floor b c)

def mul (x y : Word) : Word :=
  if nearby x && nearby y then
    ⟨minimum x.lo x.hi y.lo y.hi,-minimum (-x.hi) (-x.lo) y.lo y.hi,none⟩
  else x.prod y

end N18.Radial.Fast.ShortProduct
