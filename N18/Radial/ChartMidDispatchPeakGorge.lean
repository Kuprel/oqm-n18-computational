import N18.Radial.ChartMidDispatchPeakProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.ChartMidDispatchPeakGorge
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨1026,1539,5054,5108,false,54,515,[1539],[5108]⟩

theorem accepted : Peak.trellised 5000000000 block 4200 5600 11 250 2 13 = true := by
  native_decide

theorem done : Area.Done 1026 1539 5054 5108 := Peak.lift accepted

end Chart.First.Inland.ChartMidDispatchPeakGorge
end
end N18.Interpolation.LabelLaw.Ball
