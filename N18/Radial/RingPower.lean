import N18.Radial.RingWeight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


def atom (k : Bool) (n : ℕ) : ℚ :=
  odd_part n * (1-penalty k*((37/40:ℚ)^(n+1)-(1/2:ℚ)^(n+1)))/((n:ℚ)+1)

theorem power_interval {u v : ℝ} (h : u ≤ v) (n : ℕ) :
    (∫ x in Icc u v, x^n) = (v^(n+1) - u^(n+1))/((n:ℝ)+1) := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le h,integral_pow]

theorem atom_eval (k : Bool) (n : ℕ) :
    (∫ R, alternating k n (zed R) ∂uniform) = (atom k n : ℝ) := by
  have hj : Integrable (fun R => alternating k n (-zed R)) uniform :=
    sign_integrable (continuous_integrable (zed_cont.neg.pow n))
      ((reply_meas k).comp zed_cont.neg.measurable)
  rw [avg_abs _ (alternating_meas k n) (alternating_int k n) hj]
  let U := Icc (0:ℝ) 1
  have he : (∫ x in U, (alternating k n x+alternating k n (-x))/2) =
      ∫ x in U, (odd_part n:ℝ)*(x^n-(penalty k:ℝ)*band.indicator (fun y => y^n) x) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae (volume.ae_ne (0:ℝ)),
      ae_restrict_of_ae (volume.ae_ne (1/2:ℝ)),
      ae_restrict_of_ae (volume.ae_ne (37/40:ℝ))] with x hx h₀ h₁ h₂
    exact alternating_pair k n (lt_of_le_of_ne hx.1 h₀.symm) h₁ h₂
  have hb : MeasurableSet band := measurableSet_Icc
  have inc : band ⊆ U := by
    apply Icc_subset_Icc <;> norm_num
  have hi : Integrable (fun x : ℝ => x^n) (volume.restrict U) :=
    (continuous_id.pow n).continuousOn.integrableOn_compact isCompact_Icc
  rw [he,integral_const_mul,integral_sub hi ((hi.indicator hb).const_mul _),
    integral_const_mul,integral_indicator hb,Measure.restrict_restrict hb,
    inter_eq_self_of_subset_left inc]
  unfold U band atom
  rw [power_interval (by norm_num : (0:ℝ) ≤ 1),power_interval (by norm_num : (1/2:ℝ) ≤ 37/40),
    one_pow,zero_pow (Nat.succ_ne_zero n),sub_zero]
  push_cast
  ring

end
end N18.Interpolation.LabelLaw.Ball
