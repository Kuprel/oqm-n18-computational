import N18.Radial.ChartMidDispatchInner

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Fields1949
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

def block : Chart.Series.Block :=
  ⟨70689,89540,58555,60000,false,723,1186,[71867,73045,74224,75402,76580,77758,78936,80114,81293,82471,83649,84827,86005,87183,88362,89540],[59277,60000]⟩

theorem accepted : Dispatch.trellised block 10100 13200 9 175 = true := by
  native_decide

theorem done : Area.Done 70689 89540 58555 60000 := Dispatch.lift accepted

end Chart.First.Inland.Fields1949
end
end N18.Interpolation.LabelLaw.Ball
