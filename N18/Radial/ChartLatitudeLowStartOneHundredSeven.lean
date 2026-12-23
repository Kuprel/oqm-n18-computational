import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeLowStartSixtyThree
import N18.Radial.ChartLatitudeWideT63C0
import N18.Radial.ChartLatitudeWideT63C4
import N18.Radial.ChartLatitudeWideT63C9
import N18.Radial.ChartLatitudeLowBlockNinetyNine
import N18.Radial.ChartLatitudeWideT99C0
import N18.Radial.ChartLatitudeWideT99C4
import N18.Radial.ChartLatitudeWideT99C9

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.LowStartOneHundredSeven
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 103416 60000 70000 :=
  (Area.above (Area.above (Area.above LowStartSixtyThree.passed (Area.across (Area.across (Cover.Run.lift WideT63C0.accepted) (Cover.Run.lift WideT63C4.accepted)) (Cover.Run.lift WideT63C9.accepted))) LowBlockNinetyNine.passed) (Area.across (Area.across (Cover.Run.lift WideT99C0.accepted) (Cover.Haste.lift WideT99C4.accepted)) (Cover.Graded.lift WideT99C9.accepted)))

theorem count : ((rows p88_0 0 103416).product (cols p88_0 60000 70000)).Nodup ∧
    ((rows p88_0 0 103416).product (cols p88_0 60000 70000)).length = 1484 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_0 0 103416)
    (hb : v ∈ cols p88_0 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_0.da) (s : |bias p-rad v| ≤ rad p88_0.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.LowStartOneHundredSeven
end
end N18.Interpolation.LabelLaw.Ball
