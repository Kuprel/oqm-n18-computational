import N18.Radial.ChartMidDispatchWeaveProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields13108
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨160229,188505,58555,60000,false,1445,2403,[162586,164942,167298,169655,172011,174367,176724,179080,181436,183793,186149,188505],[60000]⟩

theorem accepted : Weave.trellised block 9980 13060 10 175 2 4 = true := by
  native_decide

theorem done : Area.Done 160229 188505 58555 60000 := Weave.lift accepted

end Chart.First.Inland.Fields13108
end
end N18.Interpolation.LabelLaw.Ball
