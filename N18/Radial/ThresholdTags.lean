import N18.Radial.ThresholdMeasure
import N18.Radial.ThresholdRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Threshold
open N18.Interpolation.LabelLaw.Ball.Offers

variable {f : Pair → ℝ} {A : Set Table}

theorem four_set (hA : MeasurableSet A) {g : Table → ℝ} (hi : Integrable g tableLaw) :
    (∫ x in A, g x ∂tableLaw) =
      (∫ S in tag true true ⁻¹' A, g (tag true true S) ∂uniform) +
      (∫ S in tag false true ⁻¹' A, g (tag false true S) ∂uniform) +
      ((∫ S in tag true false ⁻¹' A, g (tag true false S) ∂uniform) +
       (∫ S in tag false false ⁻¹' A, g (tag false false S) ∂uniform)) := by
  have hl (s b) : (∫ R, A.indicator g (tag s b R) ∂uniform) =
      ∫ R in tag s b ⁻¹' A, g (tag s b R) ∂uniform := by
    rw [← integral_indicator (tag_meas s b hA)]
    refine integral_congr_ae (ae_of_all _ fun R => ?_)
    change A.indicator g (tag s b R) = _
    by_cases he : tag s b R ∈ A
    · rw [indicator_of_mem he,indicator_of_mem (show R ∈ tag s b ⁻¹' A from he)]
    · rw [indicator_of_notMem he,indicator_of_notMem (show R ∉ tag s b ⁻¹' A from he)]
  rw [← integral_indicator hA,four (hi.indicator hA)]
  unfold northTag
  rw [hl,hl,hl,hl]

theorem masked_north (f : Pair → ℝ) (R : Frame) (x : Table) :
    masked f (northTag R,x) = f (northTag R,x) :=
  indicator_of_mem (show (northTag R,x) ∈ {y : Pair | y.1 ∈ isNorth} from ⟨rfl,rfl⟩) f

theorem col_north (hf : Positive f) (hA : MeasurableSet A) (R : Frame) :
    (∫ x in A, masked f (x,northTag R) ∂tableLaw) =
      ∫ S in northTag ⁻¹' A, f (northTag S,northTag R) ∂uniform := by
  let F := fun x : Table => f (x,northTag R)
  have he (x) : masked f (x,northTag R) = isNorth.indicator F x := by
    unfold masked F
    by_cases hx : x ∈ isNorth
    · rw [indicator_of_mem (show (x,northTag R) ∈ {y : Pair | y.1 ∈ isNorth} from hx),
        indicator_of_mem hx]
    · rw [indicator_of_notMem (show (x,northTag R) ∉ {y : Pair | y.1 ∈ isNorth} from hx),
        indicator_of_notMem hx]
  have hm : Measurable F := hf.meas.comp (measurable_id.prodMk measurable_const)
  simp_rw [he]
  rw [integral_indicator north_meas,Measure.restrict_comm north_meas,
    north_restriction,setIntegral_map hA hm.aestronglyMeasurable
      (show Measurable northTag from tag_meas true true).aemeasurable]

theorem exposure_field (hf : HasWaves f) (hA : MeasurableSet A) :
    InField (fun R => exposure tableLaw (masked f) A (northTag R)) := by
  have he (R) := four_set hA (hf.toPositive.kernel.rows (northTag R))
  simp only [exposure,masked_north,col_north hf.toPositive hA,he]
  exact (((hf.rows true true _).add (hf.rows false true _)).add
    ((hf.rows true false _).add (hf.rows false false _))).add (hf.cols _)

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
