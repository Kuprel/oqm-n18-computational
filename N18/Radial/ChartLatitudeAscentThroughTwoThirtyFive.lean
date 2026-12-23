import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeAscentThroughOneThirtyTwo
import N18.Radial.ChartLatitudeAscentSection132To152
import N18.Radial.ChartLatitudeAscentSection152To172
import N18.Radial.ChartLatitudeAscentSection172To194
import N18.Radial.ChartLatitudeAscentSection194To214
import N18.Radial.ChartLatitudeAscentSection214To235

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.AscentThroughTwoThirtyFive
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 480000 60000 70000 :=
  (Area.above (Area.above (Area.above (Area.above (Area.above AscentThroughOneThirtyTwo.passed AscentSection132To152.passed) AscentSection152To172.passed) AscentSection172To194.passed) AscentSection194To214.passed) AscentSection214To235.passed)

theorem count : ((rows p88_2 0 480000).product (cols p88_2 60000 70000)).Nodup ∧
    ((rows p88_2 0 480000).product (cols p88_2 60000 70000)).length = 5382 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_2 0 480000)
    (hb : v ∈ cols p88_2 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_2.da) (s : |bias p-rad v| ≤ rad p88_2.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.AscentThroughTwoThirtyFive
end
end N18.Interpolation.LabelLaw.Ball
