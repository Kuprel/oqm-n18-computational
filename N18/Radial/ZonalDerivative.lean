import N18.Radial.VerticalPath
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace N18.Interpolation.LabelLaw
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

theorem zonal_derivative (axis : X → Direction) (w : Direction)
    (f g : ℝ → ℝ) (hf : ∀ x ∈ Icc (-1 : ℝ) 1, HasDerivAt f (g x) x)
    (C : ℝ) (hb : ∀ x ∈ Icc (-1 : ℝ) 1, |g x| ≤ C)
    (hi : ∀ u, Integrable (fun y => f (dot u (axis y))) μ)
    (r : X → Bool) (hr : Measurable r) :
    HasDerivAt (fun s => ∫ y, f (dot (move w s) (axis y))*sign (r y) ∂μ)
      (∫ y, (g (dot w (axis y))*((axis y).z-w.z*dot w (axis y)))*sign (r y) ∂μ) 0 := by
  let F (s : ℝ) (y : X) := f (dot (move w s) (axis y))*sign (r y)
  let D (y : X) := (g (dot w (axis y))*((axis y).z-w.z*dot w (axis y)))*sign (r y)
  let Q (s : ℝ) (y : X) := (F s y-F 0 y)/s
  have hm (s : ℝ) : Integrable (F s) μ := sign_integrable (hi _) hr
  have hq (s : ℝ) : Integrable (Q s) μ := ((hm s).sub (hm 0)).div_const s
  have hd (y : X) : HasDerivAt (fun s => F s y) (D y) 0 := by
    have h : HasDerivAt f (g (dot w (axis y))) (dot (move w 0) (axis y)) := by
      rw [move_dot_zero]
      exact hf _ (dot_bounds w _)
    exact (h.comp 0 (move_deriv w (axis y))).mul_const _
  have hl : ∀ᵐ y ∂μ, Tendsto (fun s => Q s y) (𝓝[≠] 0) (𝓝 (D y)) := by
    exact ae_of_all _ fun y => by
      simpa only [Q,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using
        (hasDerivAt_iff_tendsto_slope_zero.mp (hd y))
  have hc : 0 ≤ C := (abs_nonneg _).trans (hb 0 (by norm_num))
  have he (s : ℝ) (hs : s ≠ 0) (y : X) : ‖Q s y‖ ≤ C*3 := by
    have h := (convex_Icc (-1:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hf x hx).hasDerivWithinAt)
      (fun x hx => show ‖g x‖ ≤ C by rw [Real.norm_eq_abs]; exact hb x hx)
      (dot_bounds w (axis y)) (dot_bounds (move w s) (axis y))
    simp only [Real.norm_eq_abs] at h
    have e : |sign (r y)| = 1 := by cases r y <;> simp [sign]
    unfold Q F
    rw [move_dot_zero,Real.norm_eq_abs, abs_div,← sub_mul,abs_mul,e,mul_one,
      div_le_iff₀ (abs_pos.mpr hs),mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left (move_estimate w (axis y) s) hc)
  have ht : Tendsto (fun s => ∫ y, Q s y ∂μ) (𝓝[≠] 0) (𝓝 (∫ y, D y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
      (fun s => (hq s).aestronglyMeasurable)) ?_ (integrable_const (C*3)) hl
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ae_of_all _ (he s hs)
  have eq (s : ℝ) : (∫ y, Q s y ∂μ) = ((∫ y, F s y ∂μ)-(∫ y, F 0 y ∂μ))/s := by
    unfold Q
    rw [integral_div,integral_sub (hm s) (hm 0)]
  simp_rw [eq] at ht
  apply hasDerivAt_iff_tendsto_slope_zero.mpr
  simpa only [F,D,zero_add,smul_eq_mul,div_eq_mul_inv,mul_comm] using ht

end
end N18.Interpolation.LabelLaw
