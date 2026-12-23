import N18.Radial.ChartLatitudeJointEnds

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields1681
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨14138,21208,58555,60000,false,723,1182,[15316,16495,17674,18852,20030,21208],[59278,60000]⟩

theorem accepted : Bookends.valid block 10100 13200 8 175 = true := by
  rw [← Bookends.dual_eq]
  native_decide

theorem done : Area.Done 14138 21208 58555 60000 := Bookends.lift accepted

end Chart.First.Inland.Fields1681
end
end N18.Interpolation.LabelLaw.Ball
