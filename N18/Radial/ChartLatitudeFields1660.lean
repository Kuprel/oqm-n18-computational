import N18.Radial.ChartLatitudeBookends

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields1660
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨10604,14138,58555,60000,false,723,1181,[11782,12960,14138],[59278,60000]⟩

theorem accepted : Bookends.valid block 10100 13200 8 175 = true := by
  native_decide

theorem done : Area.Done 10604 14138 58555 60000 := Bookends.lift accepted

end Chart.First.Inland.Fields1660
end
end N18.Interpolation.LabelLaw.Ball
