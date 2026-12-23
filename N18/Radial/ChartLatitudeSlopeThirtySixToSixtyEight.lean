import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeSlopeT36C0
import N18.Radial.ChartLatitudeSlopeT36C5
import N18.Radial.ChartLatitudeSlopeT36C11
import N18.Radial.ChartLatitudeSlopeT52C0
import N18.Radial.ChartLatitudeSlopeT52C5
import N18.Radial.ChartLatitudeSlopeT52C11

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.SlopeThirtySixToSixtyEight
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 262204 286212 60000 70000 :=
  (Area.above (Area.across (Area.across (Cover.ReserveDepth.lift SlopeT36C0.accepted) (Cover.ReserveDepth.lift SlopeT36C5.accepted)) (Cover.ReserveDepth.lift SlopeT36C11.accepted)) (Area.across (Area.across (Cover.ReserveDepth.lift SlopeT52C0.accepted) (Cover.ReserveDepth.lift SlopeT52C5.accepted)) (Cover.ReserveDepth.lift SlopeT52C11.accepted)))

theorem count : ((rows p88_1 262204 286212).product (cols p88_1 60000 70000)).Nodup ∧
    ((rows p88_1 262204 286212).product (cols p88_1 60000 70000)).length = 510 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_1 262204 286212)
    (hb : v ∈ cols p88_1 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_1.da) (s : |bias p-rad v| ≤ rad p88_1.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.SlopeThirtySixToSixtyEight
end
end N18.Interpolation.LabelLaw.Ball
