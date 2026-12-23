import N18.Radial.LongitudeTest

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace NorthSize
open Hats

def weight (R : Frame) := rise 0 (19/200) (height R) / (381/400)

def q (E : Set Frame) := ∫ R in E, weight R ∂uniform

theorem weight_int : Integrable weight uniform :=
  (continuous_integrable ((rise_cont _ _).comp height_cont)).div_const _

theorem weight_formula (R : Frame) :
    weight R = min (height R) (19/200) / ((19/200)*(381/400)) := by
  have hz : 0 ≤ height R := abs_nonneg _
  unfold weight rise ramp
  rw [if_neg (by norm_num : (0:ℝ) ≠ 19/200),sub_zero,sub_zero,max_eq_left hz]
  rcases le_total (height R) (19/200) with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
    ring

theorem weight_nn (R : Frame) : 0 ≤ weight R := by
  rw [weight_formula]
  exact div_nonneg (le_min (abs_nonneg _) (by norm_num)) (by norm_num)

theorem weight_mean : (∫ R, weight R ∂uniform) = 1 := by
  unfold weight
  rw [integral_div,rise_mean le_rfl (by norm_num) (by norm_num)]
  norm_num

theorem range (E : Set Frame) : q E ∈ Icc (0:ℝ) 1 := by
  refine ⟨integral_nonneg weight_nn,?_⟩
  rw [← weight_mean]
  exact setIntegral_le_integral weight_int (ae_of_all _ weight_nn)

def deficit (l : ℝ) (R : Frame) := max (l-height R) 0

theorem deficit_int (l : ℝ) : Integrable (deficit l) uniform :=
  continuous_integrable ((continuous_const.sub height_cont).max continuous_const)

theorem deficit_mean {l : ℝ} (hl : l ∈ Icc (0:ℝ) 1) :
    (∫ R, deficit l R ∂uniform) = l^2/2 := by
  have he : deficit l = fun R => l-ramp 0 (height R) + ramp l (height R) := by
    funext R
    unfold deficit ramp
    rw [sub_zero,max_eq_left (show 0 ≤ height R from abs_nonneg _)]
    rcases le_total l (height R) with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h),add_zero]
  have hi (t : ℝ) : Integrable (fun R => ramp t (height R)) uniform :=
    continuous_integrable ((height_cont.sub continuous_const).max continuous_const)
  have hj : Integrable (fun R => l-ramp 0 (height R)) uniform :=
    (integrable_const l).sub (hi 0)
  rw [he,integral_add hj (hi l),
    integral_sub (integrable_const l) (hi 0),ramp_mean le_rfl (by norm_num),
    ramp_mean hl.1 hl.2,integral_const,probReal_univ,one_smul]
  ring

theorem rearrange (E : Set Frame) {l : ℝ} (hl : l ∈ Icc (0:ℝ) (19/200)) :
    uniform.real E * l ≤ ((19/200)*(381/400)) * q E + l^2/2 := by
  have h (R : Frame) : l ≤ ((19/200)*(381/400)) * weight R + deficit l R := by
    rw [weight_formula,mul_div_cancel₀ _ (by norm_num : (19/200:ℝ)*(381/400) ≠ 0)]
    unfold deficit
    rcases le_total (height R) (19/200) with e|e
    · rw [min_eq_left e]
      linarith only [le_max_left (l-height R) 0]
    · rw [min_eq_right e]
      exact hl.2.trans (le_add_of_nonneg_right (le_max_right _ _))
  have ha := integral_mono (integrable_const l : Integrable _ (uniform.restrict E))
    ((weight_int.const_mul _).add (deficit_int l)).integrableOn h
  simp only [Pi.add_apply] at ha
  rw [setIntegral_const,smul_eq_mul,integral_add (weight_int.const_mul _).integrableOn
    (deficit_int l).integrableOn,integral_const_mul] at ha
  refine ha.trans (add_le_add le_rfl ?_)
  rw [← deficit_mean (show l ∈ Icc (0:ℝ) 1 from ⟨hl.1,hl.2.trans (by norm_num)⟩)]
  exact setIntegral_le_integral (deficit_int l) (ae_of_all _ fun _ => le_max_right _ _)

theorem small {E : Set Frame} (h : q E ≤ 27/2000) :
    uniform.real E ≤ 99/2000 := by
  linarith only [h,rearrange E (show (99/2000:ℝ) ∈ Icc 0 (19/200) by norm_num)]

end NorthSize
end
end N18.Interpolation.LabelLaw.Ball
