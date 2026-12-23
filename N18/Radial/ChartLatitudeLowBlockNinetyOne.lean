import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeWideT73C0
import N18.Radial.ChartLatitudeWideT73C4
import N18.Radial.ChartLatitudeWideT73C9
import N18.Radial.ChartLatitudeLowMiddleNinetyOne

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.LowBlockNinetyOne
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 70623 87996 60000 70000 :=
  (Area.above (Area.across (Area.across (Cover.Run.lift WideT73C0.accepted) (Cover.Run.lift WideT73C4.accepted)) (Cover.Run.lift WideT73C9.accepted)) LowMiddleNinetyOne.passed)

theorem count : ((rows p88_0 70623 87996).product (cols p88_0 60000 70000)).Nodup ∧
    ((rows p88_0 70623 87996).product (cols p88_0 60000 70000)).length = 224 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_0 70623 87996)
    (hb : v ∈ cols p88_0 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_0.da) (s : |bias p-rad v| ≤ rad p88_0.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.LowBlockNinetyOne
end
end N18.Interpolation.LabelLaw.Ball
