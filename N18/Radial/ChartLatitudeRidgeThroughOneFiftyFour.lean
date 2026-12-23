import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeRidgeThroughNinetyEight
import N18.Radial.ChartLatitudeRidgeSection98To126
import N18.Radial.ChartLatitudeRidgeSection126To154

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeThroughOneFiftyFour
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 545652 60000 70000 :=
  (Area.above (Area.above RidgeThroughNinetyEight.passed RidgeSection98To126.passed) RidgeSection126To154.passed)

theorem count : ((rows p88_3 0 545652).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 0 545652).product (cols p88_3 60000 70000)).length = 4437 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 0 545652)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeThroughOneFiftyFour
end
end N18.Interpolation.LabelLaw.Ball
