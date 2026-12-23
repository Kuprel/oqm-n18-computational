import N18.Radial.ChartLatitudeOrdered
import N18.Radial.ChartLatitudeRidgeT804C0
import N18.Radial.ChartLatitudeRidgeT804C7
import N18.Radial.ChartLatitudeRidgeT804C14
import N18.Radial.ChartLatitudeRidgeT804C21

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeSection804To828
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 783396 790751 60000 70000 :=
  (Area.across (Area.across (Area.across (Cover.Split.Streaming.lift RidgeT804C0.accepted) (Cover.Split.Streaming.lift RidgeT804C7.accepted)) (Cover.Split.Streaming.lift RidgeT804C14.accepted)) (Cover.Split.Streaming.lift RidgeT804C21.accepted))

theorem count : ((rows p88_3 783396 790751).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 783396 790751).product (cols p88_3 60000 70000)).length = 638 := by
  apply Area.count
  refine ⟨Area.chain_rows _ Area.ridge_rows _ _,?_⟩
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 783396 790751)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeSection804To828
end
end N18.Interpolation.LabelLaw.Ball
