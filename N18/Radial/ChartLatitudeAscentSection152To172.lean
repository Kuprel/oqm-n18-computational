import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeAscentT152C0
import N18.Radial.ChartLatitudeAscentT152C5
import N18.Radial.ChartLatitudeAscentT152C11
import N18.Radial.ChartLatitudeAscentT152C17

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.AscentSection152To172
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 435752 446517 60000 70000 :=
  (Area.across (Area.across (Area.across (Cover.Split.lift AscentT152C0.accepted) (Cover.Split.lift AscentT152C5.accepted)) (Cover.Split.lift AscentT152C11.accepted)) (Cover.Split.lift AscentT152C17.accepted))

theorem count : ((rows p88_2 435752 446517).product (cols p88_2 60000 70000)).Nodup ∧
    ((rows p88_2 435752 446517).product (cols p88_2 60000 70000)).length = 414 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_2 435752 446517)
    (hb : v ∈ cols p88_2 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_2.da) (s : |bias p-rad v| ≤ rad p88_2.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.AscentSection152To172
end
end N18.Interpolation.LabelLaw.Ball
