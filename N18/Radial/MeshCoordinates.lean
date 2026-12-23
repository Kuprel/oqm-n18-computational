import N18.Radial.MeshSize

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real Phase

def latitude (R : Frame) : ℝ := arcsin (Hats.height R)
def longitude (R : Frame) : ℝ := arccos (x R)

theorem latitude_range (R : Frame) : latitude R ∈ Icc 0 (π/2) :=
  ⟨arcsin_nonneg.mpr (abs_nonneg _),arcsin_le_pi_div_two _⟩

theorem longitude_range (R : Frame) : longitude R ∈ Icc 0 π :=
  ⟨arccos_nonneg _,arccos_le_pi _⟩

theorem latitude_cont : Continuous latitude := continuous_arcsin.comp Hats.height_cont
theorem longitude_meas : Measurable longitude := continuous_arccos.measurable.comp x_meas

theorem latitude_eq (R : Frame) : sin (latitude R) = Hats.height R :=
  sin_arcsin (by linarith [show 0 ≤ Hats.height R from abs_nonneg _]) (zed_bound R)

theorem longitude_eq (R : Frame) : cos (longitude R) = x R := by
  have h : x R ^ 2 + y R ^ 2 ≤ 1 := by rcases size R with e|e <;> linarith
  obtain ⟨a,b⟩ := abs_le.mp (abs_unit h).1
  exact cos_arccos a b

theorem height_lt : ∀ᵐ R ∂uniform, Hats.height R < 1 := by
  have h₀ : uniform (Hats.height ⁻¹' {1}) = 0 := by
    rw [← Measure.map_apply Hats.height_cont.measurable (measurableSet_singleton _)]
    change uniform.map (fun R => |zed R|) {1} = 0
    rw [absolute_law]
    exact measure_singleton _
  refine ae_iff.mpr (measure_mono_null ?_ h₀)
  intro R hR
  change ¬ Hats.height R < 1 at hR
  exact le_antisymm (zed_bound R) (le_of_not_gt hR)

theorem phase_ae : ∀ᵐ R ∂uniform, x R ^ 2 + y R ^ 2 = 1 := by
  filter_upwards [height_lt] with R h
  have hh := abs_lt.mp (show |zed R| < 1 from h)
  have ha : 0 < 1-zed R^2 := by nlinarith only [mul_pos (sub_pos.mpr hh.1) (sub_pos.mpr hh.2)]
  have e : east R ^ 2 + north R ^ 2 = 1-zed R ^ 2 := by linarith only [sq_sample R]
  rw [x,y,mul_pow,mul_pow,← mul_add,e,Phase.slope,div_pow,Real.sq_sqrt ha.le,div_mul_cancel₀ _ ha.ne']
  split <;> norm_num

theorem longitude_factor :
    ∀ᵐ R ∂uniform, ∀ i, slot R i = factor i (longitude R) := by
  filter_upwards [phase_ae] with R h
  exact factor_eq h (longitude_eq R)

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
