import N18.Radial.ChartCurvatureAngle
import N18.Radial.DemandChord

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Chord

theorem under {F D : ℝ → Frame → ℝ} {U : Set ℝ} {l r : ℝ}
    (hs : U ⊆ Icc l r) (hf : ∀ x ∈ U, Continuous (F x)) (hd : ∀ x ∈ U, Continuous (D x))
    (hD : ContinuousOn (Function.uncurry D) (Icc l r ×ˢ (Set.univ : Set Frame)))
    (he : ∀ x ∈ U, ∀ R, HasDerivAt (fun y => F y R) (D x R) x) :
    UnderIntegral uniform U F D := by
  refine ⟨fun x hx => (hf x hx).measurable,fun x hx => continuous_integrable (hf x hx),
    fun x hx => continuous_integrable (hd x hx),?_,he⟩
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hD
  refine ⟨fun _ => B,integrable_const _,fun x hx R => ?_⟩
  exact (Real.norm_eq_abs _).symm.trans_le (hB (x,R) ⟨hs hx,mem_univ _⟩)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
