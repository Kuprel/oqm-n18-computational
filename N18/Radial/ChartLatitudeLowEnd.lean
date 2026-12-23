import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeLowT241C0
import N18.Radial.ChartLatitudeLowT241C4
import N18.Radial.ChartLatitudeLowEndRight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.LowEnd
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 231234 235000 60000 70000 :=
  (Area.across (Area.across (Area.lift LowT241C0.accepted) (Area.lift LowT241C4.accepted)) LowEndRight.passed)

theorem count : ((rows p88_0 231234 235000).product (cols p88_0 60000 70000)).Nodup ∧
    ((rows p88_0 231234 235000).product (cols p88_0 60000 70000)).length = 28 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_0 231234 235000)
    (hb : v ∈ cols p88_0 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_0.da) (s : |bias p-rad v| ≤ rad p88_0.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.LowEnd
end
end N18.Interpolation.LabelLaw.Ball
