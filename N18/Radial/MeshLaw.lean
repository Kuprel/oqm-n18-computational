import N18.Radial.MeshCircle
import N18.Radial.MeshCoordinates

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Phase

def rotated (g f : ℝ → ℝ) (t : ℝ) (R : Frame) :=
  g (Hats.height R) * f (arccos (coord (x R) (y R) t))

theorem rotated_average (g f : ℝ → ℝ) (t : ℝ) :
    (∫ R, rotated g f t R ∂uniform) =
      ∫ R, g (Hats.height R) * f (longitude R) ∂uniform := by
  obtain ⟨L,h⟩ := turn_around t
  have e (R : Frame) : x (L*R) = coord (x R) (y R) t := by
    simp only [x,y,(h R).1,(h R).2.2,coord]
    ring
  rw [← N18.Frames.change L (fun R => g (Hats.height R) * f (longitude R))]
  congr 1
  funext R
  rw [rotated,longitude,e,Hats.height,Hats.height,(h R).2.2]

theorem rotated_int {g f : ℝ → ℝ} (hg : Continuous g) (hf : Continuous f)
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

theorem independent {g f : ℝ → ℝ} (hg : Continuous g) (hf : Continuous f)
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
    rw [intervalIntegral.integral_const_mul,average_coord hR hf]
  have h₂ : (∫ R, g (Hats.height R) ∂uniform) = ∫ z in Icc (0:ℝ) 1, g z := by
    rw [← absolute_law]
    exact (integral_map (μ:=uniform) Hats.height_cont.measurable.aemeasurable
      hg.measurable.aestronglyMeasurable).symm
  simp only [rotated_average,intervalIntegral.integral_const,smul_eq_mul,sub_zero] at h
  rw [h₁,integral_mul_const,h₂] at h
  field_simp
  linarith only [h]

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
