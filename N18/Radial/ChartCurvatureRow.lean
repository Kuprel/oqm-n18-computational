import N18.Radial.ChartCurvatureSwap

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Mesh Real N18.Interpolation.LabelLaw.Ball.Offers

variable {B T : Ball.Data} {P Q : Profile} {d c y : ℝ}
    (hB : Box.Matches B P) (hT : Box.Matches T Q)
    (hd : d ≠ 0)

include hB hT hd

theorem raw_eq (tilt : Bool) (hc : |c| < 1) (hy : 0 ≤ cos y) {R : Frame} (hR : Interior R)
    (s a : Bool) :
    raw P.shape Q.shape s d (c/d) c (sin y) a (latitude R) (longitude R) =
      readout (profiles B T) tilt d c y Two.f ((R,s),a) := by
  rw [raw,channel_full a tilt d hB hc hy hR,channel_full a tilt d hT hc hy hR,readout,value_eq]
  simp only [profiles,if_true,if_false,Bool.false_eq_true]
  field_simp
  ring

theorem row_eq (tilt : Bool) (hc : |c| < 1) (hy : 0 ≤ cos y)
    {E : Set Table} (hE : MeasurableSet E) (ps : List Patch) :
    Middle.row Q d ps E P c y = coupled (c/d) ps (slices E) - 1 +
      amount E (readout (profiles B T) tilt d c y Two.f) := by
  rw [Middle.row,deficit,amount_eq hE (source_integrable _ _ _ _ _ hc),add_sub_right_comm]
  refine congrArg (_ + ·) (integral_congr_ae (ae_restrict_of_ae ?_))
  filter_upwards [almost] with x hx
  simp only [realize,density,requote,split,lane,raw_eq hB hT hd tilt hc hy hx]

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
