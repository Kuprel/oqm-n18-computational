import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeRidgeThroughThreeHundred
import N18.Radial.ChartLatitudeRidgeSection300To324
import N18.Radial.ChartLatitudeRidgeSection324To348

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeThroughThreeFortyEight
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 623767 60000 70000 :=
  (Area.above (Area.above RidgeThroughThreeHundred.passed RidgeSection300To324.passed) RidgeSection324To348.passed)

theorem count : ((rows p88_3 0 623767).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 0 623767).product (cols p88_3 60000 70000)).length = 10063 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 0 623767)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeThroughThreeFortyEight
end
end N18.Interpolation.LabelLaw.Ball
