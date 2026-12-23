import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import N18.Radial.ChartCurvatureRotation
import N18.Radial.MeshLaw

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Curvature Real Mesh


open scoped BoundedContinuousFunction

/-- Projection magnitude and folded longitude in units of a half turn. -/
def rect (D : Rotation) (R : Frame) : ℝ × ℝ :=
  (|D.along R|, arccos (Phase.slope (D.along R) * D.slope R) / π)

def unitLaw : Measure ℝ := volume.restrict (Icc (0:ℝ) 1)

instance : IsFiniteMeasure unitLaw := by
  unfold unitLaw
  infer_instance

theorem rect_meas (D : Rotation) : Measurable (rect D) :=
  D.continuous_along.abs.measurable.prodMk
    ((continuous_arccos.measurable.comp ((Phase.slope_meas.comp
      D.continuous_along.measurable).mul D.continuous_slope.measurable)).div_const _)

theorem rect_average (D : Rotation) {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (bf : ∀ x, |f x| ≤ 1) (bg : ∀ x, |g x| ≤ 1) :
    (∫ R, f (rect D R).1 * g (rect D R).2 ∂uniform) =
      (∫ z, f z ∂unitLaw) * ∫ y, g y ∂unitLaw := by
  have e := D.invariant fun z x => f |z| * g (arccos (Phase.slope z * x) / π)
  have h := Mesh.independent hf (f := fun y => g (y/π))
    (hg.comp (continuous_id.div_const π))
    (fun z _ => bf z) (fun y _ => bg (y/π))
  rw [intervalIntegral.integral_comp_div _ pi_pos.ne', zero_div, div_self pi_pos.ne',
    smul_eq_mul, mul_div_cancel_left₀ _ pi_pos.ne',
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc] at h
  exact e.trans h

private theorem rescaled (f : ℝ →ᵇ ℝ) (x : ℝ) : |f x/(‖f‖+1)| ≤ 1 := by
  have h : 0 < ‖f‖+1 := by positivity
  rw [abs_div,abs_of_pos h,div_le_one h,← Real.norm_eq_abs]
  exact (f.norm_coe_le_norm x).trans (le_add_of_nonneg_right zero_le_one)

theorem rect_product (D : Rotation) (f g : ℝ →ᵇ ℝ) :
    (∫ R, f (rect D R).1 * g (rect D R).2 ∂uniform) =
      (∫ z, f z ∂unitLaw) * ∫ y, g y ∂unitLaw := by
  have h := rect_average D (f.continuous.div_const _) (g.continuous.div_const _)
    (rescaled f) (rescaled g)
  simp only [div_mul_div_comm,integral_div] at h
  exact (div_left_inj' (by positivity : (‖f‖+1)*(‖g‖+1) ≠ 0)).mp h

/-- The tilted coordinates have product Lebesgue law, including at the
pole. No regularity assumption on a subsequent test set is needed. -/
theorem rect_law (D : Rotation) :
    MeasurePreserving (rect D) uniform (unitLaw.prod unitLaw) := by
  refine ⟨rect_meas D,?_⟩
  apply Measure.eq_prod_of_integral_mul_boundedContinuousFunction
  intro f g
  have h : Continuous (fun p : ℝ × ℝ => f p.1 * g p.2) :=
    (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)
  rw [integral_map (rect_meas D).aemeasurable h.aestronglyMeasurable]
  exact rect_product D f g


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
