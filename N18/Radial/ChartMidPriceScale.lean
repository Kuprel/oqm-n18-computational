import N18.Radial.ChartMidCovariance
import N18.Radial.ChartMidCornerPrices
import N18.Radial.ChartMidReliable

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

def price (x : ℤ) := (x:ℝ)/priceUnit
def rate (x : ℤ) := (x:ℝ)/priceDen

def shellReal {n m : ℕ} (B : Block n m) : Rect n m :=
  fun i j => price (B i j)

theorem price_pos : (0:ℝ) < priceUnit := by norm_num [priceUnit]
theorem rate_pos : (0:ℝ) < priceDen := by norm_num [priceDen]

theorem price_mono : Monotone price :=
  fun _ _ h => div_le_div_of_nonneg_right (Int.cast_le.mpr h) price_pos.le

@[simp] theorem price_zero : price 0 = 0 := by simp [price]
@[simp] theorem price_unit : price priceUnit = 1 := div_self price_pos.ne'
@[simp] theorem price_neg (x : ℤ) : price (-x) = -price x := by
  rw [price,Int.cast_neg,neg_div,price]
@[simp] theorem price_add (x y : ℤ) : price (x+y) = price x + price y := by
  rw [price,Int.cast_add,add_div,price,price]
@[simp] theorem price_sub (x y : ℤ) : price (x-y) = price x - price y := by
  rw [price,Int.cast_sub,sub_div,price,price]
@[simp] theorem price_mag (x : ℤ) : price (mag x) = |price x| := by
  have e : mag x = |x| := by
    unfold mag
    split
    · exact (abs_of_neg ‹x < 0›).symm
    · exact (abs_of_nonneg (le_of_not_gt ‹¬x < 0›)).symm
  rw [e,price,Int.cast_abs,price,abs_div,abs_of_pos price_pos]
theorem price_mul (x y : ℤ) : price (x*y) = price x * y := by
  rw [price,Int.cast_mul,mul_div_right_comm,price]
theorem price_sum {n : ℕ} (v : Words n) : price (sumI v) = ∑ i, price (v i) := by
  simp only [price,sumI_eq,Int.cast_sum,Finset.sum_div]

theorem rootUp_pos (x : ℤ) : 0 ≤ (rootUp x:ℝ) := by unfold rootUp; rw [Int.ofNat_eq_natCast]; positivity

theorem rootUp_bound (x : ℤ) : (x:ℝ) ≤ (rootUp x:ℝ)^2 := by
  have e : x ≤ (rootUp x)^2 := by
    apply (Int.self_le_toNat x).trans
    unfold rootUp
    rw [Int.ofNat_eq_natCast]
    exact_mod_cast (Nat.lt_succ_sqrt' _).le
  exact_mod_cast e

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
