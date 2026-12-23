import N18.Radial.ChartLatitudeArea
import N18.Radial.ChartLatitudeLowStartOneHundredSeven
import N18.Radial.ChartLatitudeWideT107C0
import N18.Radial.ChartLatitudeWideT107C4
import N18.Radial.ChartLatitudeWideT107C9
import N18.Radial.ChartLatitudeWideT115C0
import N18.Radial.ChartLatitudeWideT115C4
import N18.Radial.ChartLatitudeWideT115C9

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.LowStartOneHundredTwentyThree
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 118812 60000 70000 :=
  (Area.above (Area.above LowStartOneHundredSeven.passed (Area.across (Area.across (Cover.Run.lift WideT107C0.accepted) (Cover.Run.lift WideT107C4.accepted)) (Cover.Graded.lift WideT107C9.accepted))) (Area.across (Area.across (Cover.Run.lift WideT115C0.accepted) (Cover.Run.lift WideT115C4.accepted)) (Cover.Graded.lift WideT115C9.accepted)))

theorem count : ((rows p88_0 0 118812).product (cols p88_0 60000 70000)).Nodup ∧
    ((rows p88_0 0 118812).product (cols p88_0 60000 70000)).length = 1708 := by
  apply Area.count
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_0 0 118812)
    (hb : v ∈ cols p88_0 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_0.da) (s : |bias p-rad v| ≤ rad p88_0.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.LowStartOneHundredTwentyThree
end
end N18.Interpolation.LabelLaw.Ball
