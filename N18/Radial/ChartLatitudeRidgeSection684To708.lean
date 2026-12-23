import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeRidgeT684C0
import N18.Radial.ChartLatitudeRidgeT684C7
import N18.Radial.ChartLatitudeRidgeT684C14
import N18.Radial.ChartLatitudeRidgeT684C21

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeSection684To708
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 744970 752872 60000 70000 :=
  (Area.across (Area.across (Area.across (Cover.Split.Dispatch.lift RidgeT684C0.accepted) (Cover.Split.Dispatch.lift RidgeT684C7.accepted)) (Cover.Split.Dispatch.lift RidgeT684C14.accepted)) (Cover.Split.Dispatch.lift RidgeT684C21.accepted))

theorem count : ((rows p88_3 744970 752872).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 744970 752872).product (cols p88_3 60000 70000)).length = 638 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 744970 752872)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeSection684To708
end
end N18.Interpolation.LabelLaw.Ball
