import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeRidgeThroughOneFiftyFour
import N18.Radial.ChartLatitudeRidgeSection154To182
import N18.Radial.ChartLatitudeRidgeSection182To210
import N18.Radial.ChartLatitudeRidgeSection210To234

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeThroughTwoThirtyFour
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 578521 60000 70000 :=
  (Area.above (Area.above (Area.above RidgeThroughOneFiftyFour.passed RidgeSection154To182.passed) RidgeSection182To210.passed) RidgeSection210To234.passed)

theorem count : ((rows p88_3 0 578521).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 0 578521).product (cols p88_3 60000 70000)).length = 6757 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 0 578521)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeThroughTwoThirtyFour
end
end N18.Interpolation.LabelLaw.Ball
