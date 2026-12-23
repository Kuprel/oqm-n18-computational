import N18.Radial.ChartTinyLifted

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


theorem reflect {H : ℝ × ℝ → ℝ} (hm : Measurable H) (S : Strip)
    (h : Integrable (fun R => H (rect S.D R)) uniform)
    (h' : Integrable (fun R => H ((rect S.D R).1,1-S.angle R)) uniform) :
    (∫ R, H (rect S.D R) ∂uniform) =
      ∫ R, H ((rect S.D R).1,1-S.angle R) ∂uniform := by
  let P := fun x : ℝ × ℝ => (x.1,1-x.2)
  have hm' : Measurable (H ∘ P) := hm.comp (by unfold P; fun_prop)
  have i₁ := ((rect_law S.D).integrable_comp hm.aestronglyMeasurable).mp h
  have i₂ := ((rect_law S.D).integrable_comp hm'.aestronglyMeasurable).mp h'
  change (∫ R, H (rect S.D R) ∂uniform) = ∫ R, (H ∘ P) (rect S.D R) ∂uniform
  rw [← integral_map (rect_meas S.D).aemeasurable hm.aestronglyMeasurable,
    ← integral_map (rect_meas S.D).aemeasurable hm'.aestronglyMeasurable,
    (rect_law S.D).map_eq,integral_prod _ i₁,integral_prod _ i₂]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (∫ y, H (x,y) ∂unitLaw) = ∫ y, H (x,1-y) ∂unitLaw
  rw [unitLaw,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_of_le zero_le_one]
  simpa using (intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun y : ℝ => H (x,y)) 1).symm

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
