import N18.Radial.ChartMidMass

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open Real

theorem tone_cont (h : Fin 4) : Continuous (tone h) :=
  continuous_cos.comp (continuous_const.mul continuous_id)

theorem wave_mean (n : ℤ) :
    (∫ x in (0:ℝ)..π, cos ((n:ℝ)*x)) = if n = 0 then π else 0 := by
  by_cases h : n = 0
  · simp [h]
  rw [intervalIntegral.integral_comp_mul_left cos (by exact_mod_cast h : (n:ℝ) ≠ 0),
    integral_cos,mul_zero,sin_zero,sin_int_mul_pi,sub_zero,smul_zero,if_neg h]

def ortho (i j : Fin 4) : ℚ :=
  if i = j then (if i = 0 then 1 else 1/2) else 0

theorem tone_cross (i j : Fin 4) :
    (∫ x in (0:ℝ)..π, tone i x * tone j x)/π = (ortho i j:ℝ) := by
  let a : ℤ := frequency i
  let b : ℤ := frequency j
  have eq (x : ℝ) : 2 * (tone i x * tone j x) =
      cos (((a-b:ℤ):ℝ)*x) + cos (((a+b:ℤ):ℝ)*x) := by
    simp only [tone,a,b,Int.cast_sub,Int.cast_add,Int.cast_natCast,sub_mul,add_mul,
      ← two_mul_cos_mul_cos,mul_assoc]
  have hi (n : ℤ) : IntervalIntegrable (fun x => cos ((n:ℝ)*x)) volume 0 π :=
    (continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  have e : 2 * (∫ x in (0:ℝ)..π, tone i x * tone j x) =
      (if a-b = 0 then π else 0) + (if a+b = 0 then π else 0) := by
    rw [← intervalIntegral.integral_const_mul]
    simp_rw [eq]
    rw [intervalIntegral.integral_add (hi _) (hi _),wave_mean,wave_mean]
  apply (div_eq_iff pi_pos.ne').mpr
  have h : (if a-b = 0 then π else 0) + (if a+b = 0 then π else 0) =
      2 * ((ortho i j:ℝ) * π) := by
    fin_cases i <;> fin_cases j <;> norm_num [a,b,frequency,ortho] <;> ring
  linarith only [e,h]

theorem tone_mean (h : Fin 4) :
    (∫ x in (0:ℝ)..π, tone h x)/π = if h = 0 then 1 else 0 := by
  have t := tone_cross h 0
  have e (x : ℝ) : tone 0 x = 1 := by simp [tone,frequency]
  simp only [e,mul_one] at t
  rw [t,ortho]
  split <;> simp_all

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
