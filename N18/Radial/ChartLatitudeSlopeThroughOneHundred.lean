import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeSlopeThroughSixtyEight
import N18.Radial.ChartLatitudeSlopeT68C0
import N18.Radial.ChartLatitudeSlopeT68C5
import N18.Radial.ChartLatitudeSlopeT68C11
import N18.Radial.ChartLatitudeSlopeT84C0
import N18.Radial.ChartLatitudeSlopeT84C5
import N18.Radial.ChartLatitudeSlopeT84C11

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.SlopeThroughOneHundred
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 310041 60000 70000 :=
  (Area.above (Area.above SlopeThroughSixtyEight.passed (Area.across (Area.across (Cover.ReserveDepth.lift SlopeT68C0.accepted) (Cover.ReserveDepth.lift SlopeT68C5.accepted)) (Cover.ReserveDepth.lift SlopeT68C11.accepted))) (Area.across (Area.across (Cover.Queue.lift SlopeT84C0.accepted) (Cover.Queue.lift SlopeT84C5.accepted)) (Cover.Queue.lift SlopeT84C11.accepted)))

theorem count : ((rows p88_1 0 310041).product (cols p88_1 60000 70000)).Nodup ∧
    ((rows p88_1 0 310041).product (cols p88_1 60000 70000)).length = 1683 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_1 0 310041)
    (hb : v ∈ cols p88_1 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_1.da) (s : |bias p-rad v| ≤ rad p88_1.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.SlopeThroughOneHundred
end
end N18.Interpolation.LabelLaw.Ball
