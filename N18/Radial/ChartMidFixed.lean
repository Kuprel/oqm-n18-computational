import N18.Radial.ChartFastBase

namespace N18.Radial.MidCalc
open N18.Radial.Fast


/-- Common scale used for chart sampling. -/
def unit : Int := 144115188075855872

@[inline] def high57 (x y : UInt64) :=
  leading x y * 128 + middle x y / 33554432

@[inline] def product (x y : Int) : Int :=
  let a := x.natAbs
  let b := y.natAbs
  if a < 576460752303423488 ∧ b < 576460752303423488 then
    let c := Int.ofNat (high57 a.toUInt64 b.toUInt64).toNat
    if decide (x < 0) == decide (y < 0) then c else -c
  else x*y/unit

@[inline] def clamp (x : Int) := max (-unit) (min unit x)

def recurrence (x : Int) : Nat → Int × Int
  | 0 => (unit,x)
  | n+1 =>
    let p := recurrence x n
    (p.2,2*product x p.2 - p.1)

def wave (x : Int) (n : Nat) := (recurrence x n).1

end N18.Radial.MidCalc
