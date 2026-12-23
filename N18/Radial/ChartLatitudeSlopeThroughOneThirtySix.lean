import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeSlopeThroughOneSixteen
import N18.Radial.ChartLatitudeSlopeT116C0
import N18.Radial.ChartLatitudeSlopeT116C5
import N18.Radial.ChartLatitudeSlopeT116C11

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.SlopeThroughOneThirtySix
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 336618 60000 70000 :=
  (Area.above SlopeThroughOneSixteen.passed (Area.across (Area.across (Cover.Queue.lift SlopeT116C0.accepted) (Cover.Queue.lift SlopeT116C5.accepted)) (Cover.Queue.lift SlopeT116C11.accepted)))

theorem count : ((rows p88_1 0 336618).product (cols p88_1 60000 70000)).Nodup ∧
    ((rows p88_1 0 336618).product (cols p88_1 60000 70000)).length = 2295 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_1 0 336618)
    (hb : v ∈ cols p88_1 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_1.da) (s : |bias p-rad v| ≤ rad p88_1.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.SlopeThroughOneThirtySix
end
end N18.Interpolation.LabelLaw.Ball
