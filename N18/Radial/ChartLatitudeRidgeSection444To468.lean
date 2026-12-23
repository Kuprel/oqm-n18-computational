import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeRidgeT444C0
import N18.Radial.ChartLatitudeRidgeT444C7
import N18.Radial.ChartLatitudeRidgeT444C14
import N18.Radial.ChartLatitudeRidgeT444C21

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeSection444To468
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 660324 669231 60000 70000 :=
  (Area.across (Area.across (Area.across (Cover.Split.lift RidgeT444C0.accepted) (Cover.Split.lift RidgeT444C7.accepted)) (Cover.Split.lift RidgeT444C14.accepted)) (Cover.Split.lift RidgeT444C21.accepted))

theorem count : ((rows p88_3 660324 669231).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 660324 669231).product (cols p88_3 60000 70000)).length = 638 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 660324 669231)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeSection444To468
end
end N18.Interpolation.LabelLaw.Ball
