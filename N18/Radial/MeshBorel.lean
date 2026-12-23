import N18.Radial.MosaicCoverage

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Phase

namespace Bounded
open intervalIntegral

theorem trace_int {f : ℝ → ℝ} (hc : Measurable f)
    (bf : ∀ u ∈ Icc (0:ℝ) π, |f u| ≤ 1) (a b : ℝ) :
    IntervalIntegrable (traceCircle f) volume a b := by
  have hm := hc.comp (continuous_arccos.comp continuous_cos).measurable
  rw [intervalIntegrable_iff]
  change IntegrableOn (traceCircle f) (Ioc (min a b) (max a b)) volume
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun u => ?_)
  rw [Real.norm_eq_abs]
  exact bf _ ⟨arccos_nonneg _,arccos_le_pi _⟩

theorem trace_average {f : ℝ → ℝ} (hc : Measurable f)
    (bf : ∀ u ∈ Icc (0:ℝ) π, |f u| ≤ 1) :
    (∫ t in (0:ℝ)..2*π, traceCircle f t) = 2 * ∫ t in (0:ℝ)..π, f t := by
  have hl : (∫ t in (0:ℝ)..π, traceCircle f t) = ∫ t in (0:ℝ)..π, f t := by
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le pi_pos.le]
    intro t ht
    rw [traceCircle,arccos_cos ht.1 ht.2]
  have hr := integral_comp_sub_left (a := 0) (b := π) (traceCircle f) (2*π)
  have eq (t : ℝ) : traceCircle f (2*π-t) = traceCircle f t := by
    rw [traceCircle,traceCircle,cos_two_pi_sub]
  simp only [eq,sub_zero,show 2*π-π=π by ring] at hr
  rw [← integral_add_adjacent_intervals (trace_int hc bf 0 π) (trace_int hc bf π (2*π)),
    ← hr,hl,two_mul]

theorem average_coord {a b : ℝ} (h : a^2+b^2=1) {f : ℝ → ℝ} (hc : Measurable f)
    (bf : ∀ u ∈ Icc (0:ℝ) π, |f u| ≤ 1) :
    (∫ t in (0:ℝ)..2*π, f (arccos (coord a b t))) = 2 * ∫ t in (0:ℝ)..π, f t := by
  obtain ⟨u,rfl,rfl⟩ := planar h
  have eq (t : ℝ) : f (arccos (coord (cos u) (sin u) t)) = traceCircle f (t-u) := by
    rw [traceCircle,cos_sub,coord]
  simp only [eq]
  rw [integral_comp_sub_right,show 2*π-u=0-u+2*π by ring,
    (trace_periodic f).intervalIntegral_add_eq _ 0,zero_add,trace_average hc bf]

theorem rotated_int {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    (bg : ∀ z ∈ Icc (0:ℝ) 1, |g z| ≤ 1) (bf : ∀ u ∈ Icc (0:ℝ) π, |f u| ≤ 1) :
    Integrable (Function.uncurry (rotated g f))
      ((volume.restrict (uIoc (0:ℝ) (2*π))).prod uniform) := by
  have hm : Measurable (Function.uncurry (rotated g f)) := by
    have hx := x_meas
    have hy := y_meas
    have hh := Hats.height_cont
    unfold Function.uncurry rotated coord
    fun_prop
  rw [uIoc_of_le (show (0:ℝ) ≤ 2*π by positivity)]
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (ae_of_all _ fun p => ?_)
  rcases p with ⟨t,R⟩
  change ‖g (Hats.height R)*f (arccos (coord (x R) (y R) t))‖ ≤ 1
  rw [Real.norm_eq_abs,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _)
    (bf _ ⟨arccos_nonneg _,arccos_le_pi _⟩)).trans (bg _ ⟨abs_nonneg _,zed_bound R⟩)

theorem independent {g f : ℝ → ℝ} (hg : Measurable g) (hf : Measurable f)
    (bg : ∀ z ∈ Icc (0:ℝ) 1, |g z| ≤ 1) (bf : ∀ u ∈ Icc (0:ℝ) π, |f u| ≤ 1) :
    (∫ R, g (Hats.height R) * f (longitude R) ∂uniform) =
      (∫ z in Icc (0:ℝ) 1, g z) * ((∫ u in (0:ℝ)..π, f u)/π) := by
  have h := intervalIntegral_integral_swap (f := rotated g f) (a := 0) (b := 2*π)
    (rotated_int hg hf bg bf)
  have h₁ : (∫ R, (∫ t in (0:ℝ)..2*π, rotated g f t R) ∂uniform) =
      ∫ R, g (Hats.height R) * (2 * ∫ u in (0:ℝ)..π, f u) ∂uniform := by
    refine integral_congr_ae ?_
    filter_upwards [phase_ae] with R hR
    unfold rotated
    rw [intervalIntegral.integral_const_mul,average_coord hR hf bf]
  have h₂ : (∫ R, g (Hats.height R) ∂uniform) = ∫ z in Icc (0:ℝ) 1, g z := by
    rw [← absolute_law]
    exact (integral_map (μ:=uniform) Hats.height_cont.measurable.aemeasurable
      hg.aestronglyMeasurable).symm
  simp only [rotated_average,intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
  rw [h₁,MeasureTheory.integral_mul_const,h₂] at h
  field_simp
  linarith only [h]

end Bounded
end Mesh
end
end N18.Interpolation.LabelLaw.Ball
