import N18.Radial.ChartMidDispatchScaleCanyonProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.ChartMidDispatchScaleCanyonMesa
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨0,513,5108,5162,false,54,515,[513],[5162]⟩

theorem accepted : Canyon.trellised
  ⟨⟨⟨5000000000,11⟩,⟨5000000000,9⟩,⟨5000000000,9⟩,⟨5000000000,9⟩⟩,5,110⟩ block 4200 5600 11 250 2 13 = true := by
  native_decide

theorem done : Area.Done 0 513 5108 5162 := Canyon.lift accepted

end Chart.First.Inland.ChartMidDispatchScaleCanyonMesa
end
end N18.Interpolation.LabelLaw.Ball
