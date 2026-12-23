import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeRidgeT0C0
import N18.Radial.ChartLatitudeRidgeT0C3
import N18.Radial.ChartLatitudeRidgeT0C10
import N18.Radial.ChartLatitudeRidgeT0C18
import N18.Radial.ChartLatitudeRidgeT0C26

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeStart
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 480000 481742 60000 70000 :=
  (Area.across (Area.across (Area.across (Area.across (Cover.Queue.lift RidgeT0C0.accepted) (Cover.Split.lift RidgeT0C3.accepted)) (Cover.Split.lift RidgeT0C10.accepted)) (Cover.Split.lift RidgeT0C18.accepted)) (Cover.Queue.lift RidgeT0C26.accepted))

theorem count : ((rows p88_3 480000 481742).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 480000 481742).product (cols p88_3 60000 70000)).length = 58 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 480000 481742)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeStart
end
end N18.Interpolation.LabelLaw.Ball
