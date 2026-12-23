import N18.Radial.ChartTinyShield

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole Real


def width (j : Fin 3) : ℝ := if j = 1 then 3/64 else 11/96

theorem shield_mean (j : Fin 3) :
    (∫ y in (0:ℝ)..π, shield j y) = width j * π := by
  have h2 := Mid.wave_mean 2
  have h4 := Mid.wave_mean 4
  have h6 := Mid.wave_mean 6
  have h8 := Mid.wave_mean 8
  have h10 := Mid.wave_mean 10
  norm_num only [Int.cast_ofNat,if_neg] at h2 h4 h6 h8 h10
  unfold width shield
  split_ifs <;>
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
      [intervalIntegral.integral_div,intervalIntegral.integral_add,
       intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
       intervalIntegral.integral_const,smul_eq_mul,sub_zero,h2,h4,h6,h8,h10] <;> ring

theorem shield_unit (j : Fin 3) :
    (∫ y, shield j (π*y) ∂unitLaw) = width j := by
  rw [unitLaw,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (shield j) pi_pos.ne',mul_zero,mul_one,shield_mean,
    smul_eq_mul]
  field_simp

theorem shield_nn (j : Fin 3) (y : ℝ) : 0 ≤ shield j y :=
  (le_max_left _ _).trans (shield_bounds _ _)

theorem shield_top (j : Fin 3) (y : ℝ) : shield j y ≤ 1 := by
  have h2 := abs_le.mp (abs_cos_le_one (2*y))
  have h4 := abs_le.mp (abs_cos_le_one (4*y))
  have h6 := abs_le.mp (abs_cos_le_one (6*y))
  have h8 := abs_le.mp (abs_cos_le_one (8*y))
  have h10 := abs_le.mp (abs_cos_le_one (10*y))
  unfold shield
  split_ifs <;> linarith only [h2.1,h2.2,h4.1,h4.2,h6.1,h6.2,h8.1,h8.2,h10.1,h10.2]

def roof (z : ℝ) := Hats.hat 0 (51/1000) (969/12400) z
theorem roof_knots : Hats.Knots 0 (51/1000) (969/12400) := by
  constructor <;> norm_num

def price := (19/200:ℝ) * (381/400) / (8 * (51/1000))

theorem price_le (i : Axis) :
    price * (27/2000) + (969/12400/2) * width i.2.2 ≤ mean i.2 * (1/25) := by
  unfold price mean width
  split <;> norm_num

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
