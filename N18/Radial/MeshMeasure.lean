import N18.Radial.MeshLaw
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Hats

def across (l m r φ : ℝ) := hat l m r (φ/π)

theorem across_cont (l m r : ℝ) : Continuous (across l m r) :=
  (hat_cont _ _ _).comp (continuous_id.div_const _)

theorem across_mean {l m r : ℝ} (h : Knots l m r) :
    (∫ u in (0:ℝ)..π, across l m r u) / π = (r-l)/2 := by
  have e : (∫ t in (0:ℝ)..1, hat l m r t) = (r-l)/2 := by
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_Icc_eq_integral_Ioc,
      ← absolute_law]
    exact (integral_map (μ := uniform) height_cont.measurable.aemeasurable
      (hat_cont l m r).measurable.aestronglyMeasurable).trans (hat_mean h)
  unfold across
  rw [intervalIntegral.integral_comp_div _ pi_pos.ne',zero_div,div_self pi_pos.ne',e,
    smul_eq_mul,mul_div_cancel_left₀ _ pi_pos.ne']

theorem on_meridian {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ z in Icc (0:ℝ) 1, f (arcsin z)) = ∫ u in (0:ℝ)..π/2, f u * cos u := by
  have h := intervalIntegral.integral_comp_mul_deriv (a:=0) (b:=π/2)
    (f:=sin) (f':=cos) (g:=fun z => f (arcsin z))
    (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn (hf.comp continuous_arcsin)
  rw [sin_zero,sin_pi_div_two] at h
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num),← h]
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le (by positivity : (0:ℝ) ≤ π/2)]
  intro u hu
  simp only [Function.comp_apply,arcsin_sin (by linarith [hu.1,pi_pos] : -(π/2) ≤ u) hu.2]

theorem rectangle_mean {a b c : ℝ} (h : Knots a b c) {g : ℝ → ℝ} (hg : Continuous g)
    (hb : ∀ x, |g x| ≤ 1) :
    (∫ R, g (latitude R) * across a b c (longitude R) ∂uniform) =
      (∫ u in (0:ℝ)..π/2, g u * cos u) * ((c-a)/2) := by
  have hf (u : ℝ) (_ : u ∈ Icc (0:ℝ) π) : |across a b c u| ≤ 1 := by
    rw [across,abs_of_nonneg (hat_range h _).1]
    exact (hat_range h _).2
  have v := independent (g:=fun z => g (arcsin z)) (hg.comp continuous_arcsin)
    (across_cont _ _ _) (fun z _ => hb _) hf
  rw [on_meridian hg,across_mean h] at v
  exact v

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
