import N18.Radial.ThresholdBound
import N18.Radial.ThresholdTrim

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

theorem north_restriction : tableLaw.restrict isNorth = uniform.map northTag := by
  rw [table_eq,Measure.restrict_add,Measure.restrict_add,Measure.restrict_add]
  simp only [Measure.restrict_map (tag_meas _ _) north_meas]
  have hp (s b : Bool) : tag s b ⁻¹' isNorth =
      if (s = true ∧ b = true) then univ else ∅ := by
    ext R
    cases s <;> cases b <;> simp [isNorth,tag]
  simp [hp,northTag]

theorem reference_restriction :
    reference = (tableLaw.prod tableLaw).restrict {x : Pair | x.1 ∈ isNorth} := by
  rw [reference_prod,← north_restriction,Measure.restrict_prod_eq_prod_univ]
  have he : isNorth ×ˢ (univ : Set Table) = {x : Pair | x.1 ∈ isNorth} := by ext; simp
  rw [he]

theorem cross_eq (f : Pair → ℝ) {A : Set Table} (hA : MeasurableSet A) :
    cross tableLaw (masked f) A A = ∫ x in A ×ˢ A, f x ∂reference := by
  have hh : MeasurableSet {x : Pair | x.1 ∈ isNorth} := measurable_fst north_meas
  rw [cross,masked,integral_indicator hh,Measure.restrict_restrict hh,reference_restriction,
    Measure.restrict_restrict (hA.prod hA),inter_comm]

def version (d : Table → ℝ) (hi : Integrable d tableLaw) :=
  hi.aestronglyMeasurable.mk d

theorem version_meas (d : Table → ℝ) (hi : Integrable d tableLaw) :
    Measurable (version d hi) := hi.aestronglyMeasurable.stronglyMeasurable_mk.measurable

theorem version_eq (d : Table → ℝ) (hi : Integrable d tableLaw) :
    d =ᵐ[tableLaw] version d hi := hi.aestronglyMeasurable.ae_eq_mk

theorem value_eq (f : Pair → ℝ) (d : Table → ℝ) (hi : Integrable d tableLaw)
    {A : Set Table} (hA : MeasurableSet A) :
    value tableLaw (masked f) (version d hi) A =
      (∫ x in A ×ˢ A, f x ∂reference) - ∫ x in A, d x ∂tableLaw := by
  rw [value,cross_eq f hA,integral_congr_ae (ae_restrict_of_ae (version_eq d hi).symm)]

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
