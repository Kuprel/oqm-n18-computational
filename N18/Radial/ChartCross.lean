import N18.Radial.ChartExcess

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

def mixed (a b c d : ℤ) := up (a*b+c*d) Fixed.Circle.scale
def joined (a b c d : ℤ) := up (a*b+c*d) Fixed.unit

theorem cross (a b c d : ℤ) :
    real a * mass b + real c * mass d =
      ((a*b+c*d:ℤ):ℝ)/((Fixed.unit:ℝ)*Fixed.Circle.scale) := by
  simp only [real,mass,div_mul_div_comm,Int.cast_add,Int.cast_mul,add_div]

theorem mixed_ok (a b c d : ℤ) :
    real a * mass b + real c * mass d ≤ real (mixed a b c d) := by
  rw [cross,real,div_le_div_iff₀ (mul_pos unit_cast Circle.scale_pos) unit_cast,
    mul_comm (Fixed.unit:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_up _ (by decide : 0 < Fixed.Circle.scale)) unit_cast.le

theorem joined_ok (a b c d : ℤ) :
    mass a * real b + mass c * real d ≤ mass (joined a b c d) := by
  rw [mul_comm (mass a),mul_comm (mass c),cross,mass,
    div_le_div_iff₀ (mul_pos unit_cast Circle.scale_pos) Circle.scale_pos,← mul_assoc,
    mul_comm b a,mul_comm d c]
  exact mul_le_mul_of_nonneg_right (le_up _ unit_pos) Circle.scale_pos.le

theorem dot_le {I : Type} [Fintype I] (f g : I → ℤ) :
    (∑ i, real (f i) * mass (g i)) ≤ real (up (∑ i, f i*g i) Fixed.Circle.scale) := by
  simp only [real,mass,div_mul_div_comm,← Int.cast_mul,← sum_div,← Int.cast_sum]
  rw [Int.cast_mul,div_le_div_iff₀ (mul_pos unit_cast Circle.scale_pos) unit_cast,
    mul_comm (Fixed.unit:ℝ),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_up _ (by decide : 0 < Fixed.Circle.scale)) unit_cast.le

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
