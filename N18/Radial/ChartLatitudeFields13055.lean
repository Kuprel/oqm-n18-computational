import N18.Radial.ChartMidDispatchWeaveProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields13055
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨49482,58908,58555,60000,false,1445,4724,[54195,58908],[60000]⟩

theorem accepted : Weave.trellised block 10100 13200 10 175 2 4 = true := by
  native_decide

theorem done : Area.Done 49482 58908 58555 60000 := Weave.lift accepted

end Chart.First.Inland.Fields13055
end
end N18.Interpolation.LabelLaw.Ball
