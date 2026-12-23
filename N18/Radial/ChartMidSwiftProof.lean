import N18.Radial.ChartMidSwift
import N18.Radial.ChartMidShortGramProof

namespace N18.Radial.MidCalc
open N18.Radial.Fast


namespace Swift

theorem signed (x : Int64) :
    x.toInt = if 2*x.toUInt64.toNat < 2^64 then (x.toUInt64.toNat:Int)
      else (x.toUInt64.toNat:Int) - ((2^64:Nat):Int) := by rfl

theorem small_ok (x : Int64) : small x = Limb.small x := by
  have h := UInt64.toNat_lt x.toUInt64
  apply Bool.eq_iff_iff.mpr
  simp only [small,Limb.small,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    UInt64.lt_iff_toNat_lt,Int64.lt_iff_toInt_lt,signed x]
  rw [show (576460752303423488:UInt64).toNat = 576460752303423488 by decide,
    show (17870283321406128128:UInt64).toNat = 17870283321406128128 by decide,
    show (-576460752303423488:Int64).toInt = -576460752303423488 by decide,
    show (576460752303423488:Int64).toInt = 576460752303423488 by decide]
  split <;> omega

theorem neg_ok (x : Int64) : neg x = decide (x < 0) := by
  have h := UInt64.toNat_lt x.toUInt64
  apply Bool.eq_iff_iff.mpr
  simp only [neg,decide_eq_true_eq,UInt64.le_iff_toNat_le,Int64.lt_iff_toInt_lt,signed x]
  rw [show (9223372036854775808:UInt64).toNat = 9223372036854775808 by decide,
    show (0:Int64).toInt = 0 by decide]
  split <;> omega

theorem ab_ok (x : Int64) : ab x = absWord x := by
  simp only [ab,neg_ok,decide_eq_true_eq,absWord,apply_ite Int64.toUInt64]

theorem mark_ok : mark = failed := by decide

theorem plus_ok (x y : Int64) : plus x y = Limb.plus x y := by
  simp only [plus,Limb.plus,small_ok,mark_ok]

theorem minus_ok (x y : Int64) : minus x y = Limb.minus x y := by
  simp only [minus,Limb.minus,small_ok,mark_ok]

theorem times_ok (x y : Int64) : times x y = Limb.times x y := by
  simp only [times,Limb.times,small_ok,mark_ok,neg_ok,ab_ok]

end Swift

end N18.Radial.MidCalc
