import N18.Radial.ChartInputs

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed

def unit : ℤ := 2199023255552

def down (x d : ℤ) : ℤ := x / d

def up (x d : ℤ) : ℤ := -down (-x) d

theorem unit_pos : (0:ℤ) < unit := by decide
theorem unit_cast : (0:ℝ) < unit := by exact_mod_cast unit_pos

theorem down_le (x : ℤ) {d : ℤ} (hd : 0 < d) :
    (down x d : ℝ) * d ≤ x := by
  exact_mod_cast Int.ediv_mul_le x hd.ne'

theorem le_up (x : ℤ) {d : ℤ} (hd : 0 < d) :
    (x:ℝ) ≤ (up x d : ℝ) * d := by
  have h := down_le (-x) hd
  rw [Int.cast_neg] at h
  rw [up,Int.cast_neg,neg_mul]
  exact le_neg.mpr h

def real (x : ℤ) : ℝ := x / (unit:ℝ)

theorem real_le {m n : ℤ} (h : m ≤ n) : real m ≤ real n :=
  div_le_div_of_nonneg_right (Int.cast_le.mpr h) unit_cast.le

theorem real_neg (x : ℤ) : real (-x) = -real x := by
  rw [real,Int.cast_neg,neg_div,real]

theorem real_add (x y : ℤ) : real (x+y) = real x + real y := by
  rw [real,Int.cast_add,add_div,real,real]

theorem real_scale (x y : ℤ) : real (x*y) = (x:ℝ) * real y := by
  rw [real,Int.cast_mul,mul_div_assoc,real]

theorem real_unit (x : ℤ) : real (x*unit) = x := by
  rw [real_scale,real,div_self unit_cast.ne',mul_one]

theorem product (x y : ℤ) :
    real x * real y ∈ Icc (real (down (x*y) unit)) (real (up (x*y) unit)) := by
  unfold real
  rw [div_mul_div_comm,← Int.cast_mul]
  have h := unit_cast
  constructor
  · rw [div_le_div_iff₀ h (mul_pos h h),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (down_le _ unit_pos) h.le
  · rw [div_le_div_iff₀ (mul_pos h h) h,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_up _ unit_pos) h.le

end Chart.Fixed
end
end N18.Interpolation.LabelLaw.Ball
