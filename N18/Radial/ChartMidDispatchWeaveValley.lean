import N18.Radial.ChartMidDispatchWeaveProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.ChartMidDispatchWeaveValley
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨0,3772,29600,30500,false,450,1272,[1258,2515,3772],[30050,30500]⟩

theorem accepted : Weave.trellised block 6100 8300 10 175 2 4 = true := by
  native_decide

theorem done : Area.Done 0 3772 29600 30500 := Weave.lift accepted

end Chart.First.Inland.ChartMidDispatchWeaveValley
end
end N18.Interpolation.LabelLaw.Ball
