import N18.Radial.ChartMidMeridianTable
import N18.Radial.ChartMidOutlineProof

namespace N18.Radial.TinyNative.Delta.Meridian.Table
open Shifted Quick

theorem ceilPair_eq (x y : ℚ) :
    ceilPair x y = up (x*y) := by
  rw [ceilPair,upDiv,Quick.up,Quick.down,← Rat.floor_intCast_div_natCast]
  apply congrArg Neg.neg
  apply congrArg Int.floor
  push_cast
  rw [neg_div,← neg_mul, mul_div_right_comm,← div_mul_div_comm,
    Rat.num_div_den,Rat.num_div_den]
  simp only [neg_mul]

theorem fraction_eq (x y : ℚ) :
    ((max 0 (x.num*y.num):ℤ):ℚ) / ((x.den:ℚ)*y.den) = max 0 (x*y) := by
  push_cast
  have hd : 0 ≤ (x.den:ℚ)*y.den := by positivity
  have e : (x.num:ℚ) * y.num / ((x.den:ℚ)*y.den) = x*y := by
    rw [← div_mul_div_comm,Rat.num_div_den,Rat.num_div_den]
  rw [← e]
  rcases le_total 0 ((x.num:ℚ)*y.num) with h|h
  · rw [max_eq_right h,max_eq_right (div_nonneg h hd)]
  · rw [max_eq_left h,max_eq_left (div_nonpos_of_nonpos_of_nonneg h hd),zero_div]

theorem ceilTriple_eq (x y z : ℚ) :
    ceilTriple x y z = up (max 0 (x*y)*z) := by
  rw [ceilTriple,upDiv,Quick.up,Quick.down,← Rat.floor_intCast_div_natCast]
  apply congrArg Neg.neg
  apply congrArg Int.floor
  rw [Int.cast_neg,Int.cast_mul,Int.cast_mul,Nat.cast_mul,Nat.cast_mul]
  rw [neg_div,← neg_mul,mul_div_right_comm,← div_mul_div_comm,
    fraction_eq,Rat.num_div_den]
  simp only [neg_mul]

end N18.Radial.TinyNative.Delta.Meridian.Table
