import N18.Radial.MeshGrid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Mesh
open Real

theorem both_ae {X : Type} [MeasurableSpace X] {μ : Measure X}
    {P : X × Bool → Prop} (h : ∀ b, ∀ᵐ x ∂μ, P (x,b)) :
    ∀ᵐ x ∂both μ, P x := by
  rw [both,ae_add_measure_iff,(measurableEmbedding_prod_mk_right true).ae_map_iff,
    (measurableEmbedding_prod_mk_right false).ae_map_iff]
  exact ⟨h true,h false⟩

theorem table_ae {P : Table → Prop} (h : ∀ s b, ∀ᵐ R ∂uniform, P ((R,s),b)) :
    ∀ᵐ x ∂tableLaw, P x :=
  both_ae fun b => both_ae fun s => h s b

theorem height_pos : ∀ᵐ R ∂uniform, 0 < Hats.height R := by
  have h₀ : uniform (Hats.height ⁻¹' {0}) = 0 := by
    rw [← Measure.map_apply Hats.height_cont.measurable (measurableSet_singleton _)]
    change uniform.map (fun R => |zed R|) {0} = 0
    rw [absolute_law]
    exact measure_singleton _
  refine ae_iff.mpr (measure_mono_null ?_ h₀)
  intro R hR
  change ¬ 0 < Hats.height R at hR
  exact le_antisymm (le_of_not_gt hR) (abs_nonneg _)

theorem longitude_pos : ∀ᵐ R ∂uniform, 0 < longitude R := by
  let f : ℝ → ℝ := ({0} : Set ℝ).indicator (fun _ => 1)
  have hf : Measurable f := measurable_const.indicator (measurableSet_singleton _)
  have bf (u : ℝ) (_ : u ∈ Icc (0:ℝ) π) : |f u| ≤ 1 := by
    unfold f
    by_cases h : u ∈ ({0} : Set ℝ) <;> simp [h]
  have a := Bounded.independent (g := fun _ => (1:ℝ)) measurable_const hf
    (by intro z _; norm_num) bf
  have v : (∫ t in (0:ℝ)..π, f t) = 0 := by
    rw [intervalIntegral.integral_of_le pi_pos.le]
    unfold f
    rw [integral_indicator (measurableSet_singleton _)]
    simp
  simp only [one_mul,v,zero_div,mul_zero] at a
  have h₀ : uniform (longitude ⁻¹' {0}) = 0 := by
    have h : f ∘ longitude = (longitude ⁻¹' {0}).indicator (fun _ => (1:ℝ)) := by
      ext R
      by_cases h : longitude R = 0 <;> simp [f,indicator,h]
    change (∫ R, (f ∘ longitude) R ∂uniform) = 0 at a
    rw [h,integral_indicator (longitude_meas (measurableSet_singleton _)),setIntegral_const,
      smul_eq_mul,mul_one,measureReal_eq_zero_iff] at a
    exact a
  refine ae_iff.mpr (measure_mono_null ?_ h₀)
  intro R hR
  change ¬ 0 < longitude R at hR
  exact le_antisymm (le_of_not_gt hR) (longitude_range R).1

end Mesh
end
end N18.Interpolation.LabelLaw.Ball
