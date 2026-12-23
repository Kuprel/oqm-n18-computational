import N18.Radial.ChartMidInvoice
import N18.Radial.ChartMidShortGram

namespace N18.Radial.MidCalc
open N18.Radial.Fast


/- Compare unsigned words with explicit cutoffs. This gives the same
signed safety checks while leaving the constants as machine literals. -/
namespace Swift

@[inline] def small (x : Int64) :=
  let u := x.toUInt64
  decide (u < 576460752303423488) || decide (17870283321406128128 < u)

@[inline] def neg (x : Int64) := decide (9223372036854775808 ≤ x.toUInt64)

@[inline] def ab (x : Int64) := if neg x then (-x).toUInt64 else x.toUInt64

@[inline] def mark : Int64 := (9223372036854775807:UInt64).toInt64

@[inline] def plus (x y : Int64) : Int64 :=
  if small x && small y then x+y else mark

@[inline] def minus (x y : Int64) : Int64 :=
  if small x && small y then x-y else mark

@[inline] def times (x y : Int64) : Int64 :=
  if small x && small y then
    let z := (high57 (ab x) (ab y)).toInt64
    if neg x == neg y then z else -z
  else mark

end Swift

end N18.Radial.MidCalc
