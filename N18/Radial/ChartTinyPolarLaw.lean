import N18.Radial.ChartTinyRect
import N18.Radial.ChartMidTone

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Curvature Real Mesh Phase


/-- Angular mass of one degree-four basis slot on a full meridian. -/
def mean (i : Slot) : ℝ := if i.2 = 1 then 1/8 else 3/16

theorem mean_pos (i : Slot) : 0 < mean i := by unfold mean; split <;> norm_num

theorem mean_eq (i : Slot) :
    (∫ x in (0:ℝ)..π, Mesh.factor i x) = mean i * π := by
  have h1 := Mid.wave_mean 1
  have h2 := Mid.wave_mean 2
  have h3 := Mid.wave_mean 3
  have h4 := Mid.wave_mean 4
  have h5 := Mid.wave_mean 5
  norm_num only [Int.cast_one,Int.cast_ofNat, one_mul, if_neg] at h1 h2 h3 h4 h5
  simp_rw [factor_eq_harmonics]
  rcases i with ⟨b,k⟩
  fin_cases k <;> cases b <;> simp [harmonics,mean] <;>
    simp (disch := apply Continuous.intervalIntegrable; fun_prop) only
      [intervalIntegral.integral_neg,intervalIntegral.integral_add,
       intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,
       intervalIntegral.integral_const,smul_eq_mul,sub_zero,h1,h2,h3,h4,h5] <;> ring

theorem mean_unit (i : Slot) :
    (∫ y, Mesh.factor i (π*y) ∂unitLaw) = mean i := by
  rw [unitLaw,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_mul_left (Mesh.factor i) pi_pos.ne',mul_zero,mul_one,mean_eq,
    smul_eq_mul]
  field_simp

def polar : Rotation := ⟨1,0,-1,by norm_num,by norm_num⟩

theorem polar_eq (R : Frame) :
    rect polar R = (Hats.height R,longitude R / π) := by
  simp [polar,rect,Rotation.along,Rotation.slope,Hats.height,longitude,x]

theorem slot_law (i : Slot) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ R, g (Hats.height R)*slot R i ∂uniform) =
      (∫ z, g z ∂unitLaw) * mean i := by
  have hf : Continuous (fun y => Mesh.factor i (π*y)) := by
    rcases i with ⟨b,j⟩
    fin_cases j <;> cases b <;> simp [Mesh.factor] <;> fun_prop
  have h : Measurable (fun p : ℝ × ℝ => g p.1 * Mesh.factor i (π*p.2)) :=
    (hg.comp measurable_fst).mul (hf.measurable.comp measurable_snd)
  rw [← mean_unit,← integral_prod_mul,← (rect_law polar).map_eq,
    integral_map (rect_meas polar).aemeasurable h.aestronglyMeasurable]
  refine integral_congr_ae ?_
  filter_upwards [longitude_factor] with R hR
  simp [polar_eq,hR i,mul_div_cancel₀ _ pi_pos.ne']


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
