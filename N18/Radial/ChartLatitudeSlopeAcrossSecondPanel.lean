import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeSlopeThroughOneThirtySix
import N18.Radial.ChartLatitudeGapT136C0
import N18.Radial.ChartLatitudeGapT136C2
import N18.Radial.ChartLatitudeGapT136C5
import N18.Radial.ChartLatitudeGapT136C7
import N18.Radial.ChartLatitudeGapT136C9
import N18.Radial.ChartLatitudeSlopeT136C11
import N18.Radial.ChartLatitudeAscentStart

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.SlopeAcrossSecondPanel
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 355366 60000 70000 :=
  (Area.above (Area.above SlopeThroughOneThirtySix.passed (Area.across (Area.across (Area.across (Area.across (Area.across (Cover.ReserveDepth.lift GapT136C0.accepted) (Cover.ReserveDepth.lift GapT136C2.accepted)) (Cover.Split.lift GapT136C5.accepted)) (Cover.Split.lift GapT136C7.accepted)) (Cover.Split.lift GapT136C9.accepted)) (Cover.Queue.lift SlopeT136C11.accepted))) AscentStart.passed)

theorem count : ((rows p88_1 0 355366).product (cols p88_1 60000 70000)).Nodup ∧
    ((rows p88_1 0 355366).product (cols p88_1 60000 70000)).length = 2669 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_1 0 355366)
    (hb : v ∈ cols p88_1 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_1.da) (s : |bias p-rad v| ≤ rad p88_1.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.SlopeAcrossSecondPanel
end
end N18.Interpolation.LabelLaw.Ball
