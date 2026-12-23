import N18.Radial.ChartLatitudeOrdered
import N18.Radial.ChartLatitudeRailExtend
import N18.Radial.ChartLatitudeRidgeThroughEightTwentyEight
import N18.Radial.ChartLatitudeRailSpan205000To210000

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RailThrough795000
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 795000 60000 70000 :=
  Area.extend_secured RidgeThroughEightTwentyEight.passed RailSpan205000To210000.closed (by norm_num) (by norm_num) (by norm_num)

theorem count : ((rows p88_3 0 795000).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 0 795000).product (cols p88_3 60000 70000)).length = 24389 := by
  apply Area.count
  refine ⟨Area.chain_rows _ Area.ridge_rows _ _,?_⟩
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 0 795000)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RailThrough795000
end
end N18.Interpolation.LabelLaw.Ball
