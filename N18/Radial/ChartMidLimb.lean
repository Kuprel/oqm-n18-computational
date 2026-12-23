import N18.Radial.ChartMidShared

namespace N18.Radial.MidCalc
open N18.Radial.Fast


/- A word is accepted only when it stays inside ±4 in fixed point.
A failed intermediate propagates to the end of the computation, where
the caller evaluates the original unbounded integer formula. -/
namespace Limb

@[inline] def small (x : Int64) :=
  decide (-576460752303423488 < x) && decide (x < 576460752303423488)

@[inline] def ofInt (x : Int) : Int64 :=
  if Word.fits x then Int64.ofInt x else failed

@[inline] def plus (x y : Int64) : Int64 :=
  if small x && small y then x+y else failed

@[inline] def minus (x y : Int64) : Int64 :=
  if small x && small y then x-y else failed

@[inline] def times (x y : Int64) : Int64 :=
  if small x && small y then
    let z := (high57 (absWord x) (absWord y)).toInt64
    if decide (x < 0) == decide (y < 0) then z else -z
  else failed

@[inline] def resolve (x : Int64) (fallback : Unit → Int) :=
  if small x then x.toInt else fallback ()

end Limb

end N18.Radial.MidCalc
