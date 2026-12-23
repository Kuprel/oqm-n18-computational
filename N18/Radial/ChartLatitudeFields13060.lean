import N18.Radial.ChartMidDispatchWeaveProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields13060
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨58908,70689,58555,60000,false,1445,2365,[61264,63620,65977,68333,70689],[60000]⟩

theorem accepted : Weave.trellised block 9980 13060 10 175 2 4 = true := by
  native_decide

theorem done : Area.Done 58908 70689 58555 60000 := Weave.lift accepted

end Chart.First.Inland.Fields13060
end
end N18.Interpolation.LabelLaw.Ball
