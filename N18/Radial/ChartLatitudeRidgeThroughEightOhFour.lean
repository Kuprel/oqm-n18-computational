import N18.Radial.ChartLatitudeOrdered
import N18.Radial.ChartLatitudeRidgeThroughThreeFortyEight
import N18.Radial.ChartLatitudeRidgeSection348To372
import N18.Radial.ChartLatitudeRidgeSection372To396
import N18.Radial.ChartLatitudeRidgeSection396To420
import N18.Radial.ChartLatitudeRidgeSection420To444
import N18.Radial.ChartLatitudeRidgeSection444To468
import N18.Radial.ChartLatitudeRidgeSection468To492
import N18.Radial.ChartLatitudeRidgeSection492To516
import N18.Radial.ChartLatitudeRidgeSection516To540
import N18.Radial.ChartLatitudeRidgeSection540To564
import N18.Radial.ChartLatitudeRidgeSection564To588
import N18.Radial.ChartLatitudeRidgeSection588To612
import N18.Radial.ChartLatitudeRidgeSection612To636
import N18.Radial.ChartLatitudeRidgeSection636To660
import N18.Radial.ChartLatitudeRidgeSection660To684
import N18.Radial.ChartLatitudeRidgeSection684To708
import N18.Radial.ChartLatitudeRidgeSection708To732
import N18.Radial.ChartLatitudeRidgeSection732To756
import N18.Radial.ChartLatitudeRidgeSection756To780
import N18.Radial.ChartLatitudeRidgeSection780To804

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RidgeThroughEightOhFour
open Mesh Real Area


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem passed : Done 0 783396 60000 70000 :=
  (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above (Area.above RidgeThroughThreeFortyEight.passed RidgeSection348To372.passed) RidgeSection372To396.passed) RidgeSection396To420.passed) RidgeSection420To444.passed) RidgeSection444To468.passed) RidgeSection468To492.passed) RidgeSection492To516.passed) RidgeSection516To540.passed) RidgeSection540To564.passed) RidgeSection564To588.passed) RidgeSection588To612.passed) RidgeSection612To636.passed) RidgeSection636To660.passed) RidgeSection660To684.passed) RidgeSection684To708.passed) RidgeSection708To732.passed) RidgeSection732To756.passed) RidgeSection756To780.passed) RidgeSection780To804.passed)

theorem count : ((rows p88_3 0 783396).product (cols p88_3 60000 70000)).Nodup ∧
    ((rows p88_3 0 783396).product (cols p88_3 60000 70000)).length = 23287 := by
  apply Area.count
  refine ⟨Area.chain_rows _ Area.ridge_rows _ _,?_⟩
  decide +kernel

theorem paid {u v : ℕ} (ha : u ∈ rows p88_3 0 783396)
    (hb : v ∈ cols p88_3 60000 70000) {p t : ℝ} {E : Set Frame}
    (hp : 1/2 ≤ p) (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (r : |arcsin t - arc u| ≤ rad p88_3.da) (s : |bias p-rad v| ≤ rad p88_3.dc)
    (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Area.whole passed ha hb hp h ht r s he

end Chart.Latitude.RidgeThroughEightOhFour
end
end N18.Interpolation.LabelLaw.Ball
