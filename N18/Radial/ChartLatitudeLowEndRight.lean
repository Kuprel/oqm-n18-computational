import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeLowT241C5
import N18.Radial.ChartLatitudeLowT241C10

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.LowEndRight
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 231234 235000 63571 70000 :=
  (Area.across (Area.lift LowT241C5.accepted) (Area.lift LowT241C10.accepted))

theorem count : ((rows p88_0 231234 235000).product (cols p88_0 63571 70000)).Nodup ∧
    ((rows p88_0 231234 235000).product (cols p88_0 63571 70000)).length = 16 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_0 231234 235000)
    (hb : v ∈ cols p88_0 63571 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_0.da) (s : |bias p-rad v| ≤ rad p88_0.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.LowEndRight
end
end N18.Interpolation.LabelLaw.Ball
