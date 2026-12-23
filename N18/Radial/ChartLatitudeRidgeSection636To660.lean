import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeRidgeT636C0
import N18.Radial.ChartLatitudeRidgeT636C7
import N18.Radial.ChartLatitudeRidgeT636C14
import N18.Radial.ChartLatitudeRidgeT636C21

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeSection636To660
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 728851 736963 60000 70000 :=
  (Area.across (Area.across (Area.across (Cover.Split.Dispatch.lift RidgeT636C0.accepted) (Cover.Split.Dispatch.lift RidgeT636C7.accepted)) (Cover.Split.Dispatch.lift RidgeT636C14.accepted)) (Cover.Split.Dispatch.lift RidgeT636C21.accepted))

theorem count : ((rows p88_3 728851 736963).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 728851 736963).product (cols p88_3 60000 70000)).length = 638 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 728851 736963)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeSection636To660
end
end N18.Interpolation.LabelLaw.Ball
