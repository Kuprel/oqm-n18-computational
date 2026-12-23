import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeRidgeThroughTwoThirtyFour
import N18.Radial.ChartLatitudeRidgeSection234To258
import N18.Radial.ChartLatitudeRidgeSection258To276
import N18.Radial.ChartLatitudeRidgeSection276To300

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeThroughThreeHundred
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 604952 60000 70000 :=
  (Area.above (Area.above (Area.above RidgeThroughTwoThirtyFour.passed RidgeSection234To258.passed) RidgeSection258To276.passed) RidgeSection276To300.passed)

theorem count : ((rows p88_3 0 604952).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 0 604952).product (cols p88_3 60000 70000)).length = 8671 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 0 604952)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeThroughThreeHundred
end
end N18.Interpolation.LabelLaw.Ball
