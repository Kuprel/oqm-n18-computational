import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeRidgeStart
import N18.Radial.ChartLatitudeRidgeT4C0
import N18.Radial.ChartLatitudeRidgeT4C7
import N18.Radial.ChartLatitudeRidgeT4C14
import N18.Radial.ChartLatitudeRidgeT4C21

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeFourTwentyTwo
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 480000 489560 60000 70000 :=
  (Area.above RidgeStart.passed (Area.across (Area.across (Area.across (Cover.Split.lift RidgeT4C0.accepted) (Cover.Split.lift RidgeT4C7.accepted)) (Cover.Split.lift RidgeT4C14.accepted)) (Cover.Split.lift RidgeT4C21.accepted)))

theorem count : ((rows p88_3 480000 489560).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 480000 489560).product (cols p88_3 60000 70000)).length = 580 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 480000 489560)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeFourTwentyTwo
end
end N18.Interpolation.LabelLaw.Ball
