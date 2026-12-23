import N18.Radial.ThresholdTags

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

def northSet (d : Table → ℝ) (hi : Integrable d tableLaw) (v : Vector9) :=
  {R | version d hi (northTag R) ≤ field v R}

theorem northSet_meas (d : Table → ℝ) (hi : Integrable d tableLaw) (v : Vector9) :
    MeasurableSet (northSet d hi v) := by
  have hv : Measurable (field v) :=
    Finset.measurable_fun_sum _ fun i _ =>
      measurable_const.mul ((nodes i.1).feature_meas i.2)
  exact measurableSet_le ((version_meas d hi).comp (tag_meas true true)) hv

/-- Every measurable set of labels is dominated by one whose northern choice is
a single superlevel test against a linear combination of the 63 features. -/
theorem threshold_witness {f : Pair → ℝ} (hf : HasWaves f)
    {d : Table → ℝ} (hi : Integrable d tableLaw) {A : Set Table} (hA : MeasurableSet A) :
    ∃ (v : Vector9) (C : Set Table), MeasurableSet C ∧ northTag ⁻¹' C = northSet d hi v ∧
      (∫ x in A ×ˢ A, f x ∂reference) - (∫ x in A, d x ∂tableLaw) ≤
      (∫ x in C ×ˢ C, f x ∂reference) - ∫ x in C, d x ∂tableLaw := by
  have k := (masked_pos hf.toPositive).kernel
  have hm := version_meas d hi
  obtain ⟨B,hB,_,he⟩ := improve k hm (hi.congr (version_eq d hi)) hA
  obtain ⟨v,hv⟩ := exposure_field hf hB
  have hc := next_meas k hm B
  refine ⟨v,_,hc,?_,?_⟩
  · ext R
    simp only [mem_preimage,nextSet,northSet,mem_ofPred_eq,hv]
  · rw [← value_eq f d hi hA,← value_eq f d hi hc]
    exact he

theorem threshold_test {f : Pair → ℝ} (hf : HasWaves f)
    {d : Table → ℝ} (hi : Integrable d tableLaw)
    (test : ∀ (v : Vector9) (C : Set Table), MeasurableSet C →
      northTag ⁻¹' C = northSet d hi v →
      (∫ x in C ×ˢ C, f x ∂reference) ≤ ∫ x in C, d x ∂tableLaw) :
    ∀ A : Set Table, MeasurableSet A →
      (∫ x in A ×ˢ A, f x ∂reference) ≤ ∫ x in A, d x ∂tableLaw := by
  intro A hA
  obtain ⟨v,C,hC,hv,he⟩ := threshold_witness hf hi hA
  exact sub_nonpos.mp (he.trans (sub_nonpos.mpr (test v C hC hv)))

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
