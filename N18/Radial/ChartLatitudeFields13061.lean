import N18.Radial.ChartMidDispatchWeaveProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields13061
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨131954,160229,58555,60000,false,1445,4777,[136666,141379,146091,150804,155517,160229],[60000]⟩

theorem accepted : Weave.trellised block 10100 13200 10 175 2 4 = true := by
  native_decide

theorem done : Area.Done 131954 160229 58555 60000 := Weave.lift accepted

end Chart.First.Inland.Fields13061
end
end N18.Interpolation.LabelLaw.Ball
