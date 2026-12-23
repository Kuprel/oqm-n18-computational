import N18.Radial.ChartTinyPolarLaw
import N18.Radial.ChartTinyCharged

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Real Mesh Phase Schur Bank N18.Interpolation.LabelLaw.Ball.Offers


def band (l u : ℝ) := Hats.height ⁻¹' Icc l u
theorem band_meas (l u : ℝ) : MeasurableSet (band l u) :=
  Hats.height_cont.measurable measurableSet_Icc

theorem slot_law_set (i : Slot) (l u : ℝ) {g : ℝ → ℝ} (hg : Measurable g) :
    (∫ R in band l u, g (Hats.height R)*slot R i ∂uniform) =
      (∫ R in band l u, g (Hats.height R) ∂uniform) * mean i := by
  let f := (Icc l u).indicator g
  have hf : Measurable f := hg.indicator measurableSet_Icc
  have z : (∫ x, f x ∂unitLaw) = ∫ R, f (Hats.height R) ∂uniform := by
    rw [unitLaw,← absolute_law]
    exact integral_map Hats.height_cont.measurable.aemeasurable hf.aestronglyMeasurable
  rw [← integral_indicator (band_meas l u),← integral_indicator (band_meas l u)]
  refine Eq.trans ?_ ((slot_law i hf).trans (congrArg (· * mean i) z))
  refine integral_congr_ae (ae_of_all _ fun R => ?_)
  by_cases h : Hats.height R ∈ Icc l u <;> simp [f,band,h]

def meridian : Strip := ⟨polar,1,0,1,0,1,zero_lt_one,Or.inl rfl,zero_le_one⟩

theorem meridian_band (l u : ℝ) : band l u ⊆ meridian.band l u := by
  intro R hR
  have h := longitude_range R
  simp [Strip.band,meridian,Strip.y,Strip.angle,polar_eq,
    div_nonneg h.1 pi_pos.le,(div_le_one pi_pos).mpr h.2]
  exact hR

theorem zonal_bound (i : Slot) {l u P Q : ℝ} (hl : l ≤ u) (hq : 0 ≤ Q) :
    2*(∫ R in band l u, max 0 (P-Q*(Hats.height R-l))*slot R i ∂uniform) ≤
      gain P Q (u-l)*mean i := by
  have h := meridian.excess (P := P) (band_meas l u) (meridian_band l u) hl hq
  simp only [meridian,Strip.y,Strip.weight,polar_eq,sub_zero,one_mul,div_one] at h
  rw [slot_law_set i l u (g := fun z => max 0 (P-Q*(z-l))) (by fun_prop),← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (mean_pos i).le

theorem Major.zonal {A : Set Table} {F : Table → ℝ} (s b : Bool)
    (i : Slot) {l u H P Q : ℝ} (hl : l ≤ u) (hn : 0 ≤ H) (hq : 0 ≤ Q)
    (h : ∀ x ∈ A, ∃ R ∈ band l u, x = tag s b R ∧
      F x ≤ H*slot R i*max 0 (P-Q*(Hats.height R-l))) :
    Major A F (mean i*(H*gain P Q (u-l))/2) := by
  let G (R : Frame) := max 0 (P-Q*(Hats.height R-l))
  have ig : Integrable G uniform := continuous_integrable (by unfold G; have h := Hats.height_cont; fun_prop)
  have hi : Integrable (fun R => G R * slot R i) uniform := by
    apply ig.mono' ((by unfold G; have h := Hats.height_cont; fun_prop :
      Measurable G).mul (slot_meas _)).aestronglyMeasurable
    refine ae_of_all _ fun R => ?_
    change ‖G R * slot R i‖ ≤ G R
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (show 0 ≤ G R from le_max_left _ _) (slot_nn _ _))]
    exact mul_le_of_le_one_right (le_max_left _ _) (slot_le _ _)
  refine Major.tile s b _ (band_meas l u) _ (hi.const_mul H)
    (fun R => mul_nonneg hn (mul_nonneg (le_max_left _ _) (slot_nn _ _))) ?_ ?_
  · intro x hx
    obtain ⟨R,hr,e,f⟩ := h x hx
    exact ⟨R,hr,e,by simpa only [G,mul_assoc,mul_comm (slot _ _)] using f⟩
  rw [integral_const_mul]
  unfold G
  linarith only [mul_le_mul_of_nonneg_left (zonal_bound (P := P) i hl hq) hn]


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
