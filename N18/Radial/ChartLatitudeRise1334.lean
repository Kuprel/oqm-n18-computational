import N18.Radial.ChartFirstInlandPacked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Rise1334
open Tiny.Arch


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def steps : List RunRow :=
  [Cruise.row 370 5 40 24 3,
   Cruise.row 450 5 40 24 3,
   Cruise.row 540 5 40 24 3,
   Cruise.row 635 5 40 24 3,
   Cruise.row 735 5 40 24 3]

theorem accepted : First.Inland.Endpoint.packed 9 20 999265 999700 true steps = true := by
  native_decide

theorem done : Done 999265 999700 9 20 := First.Inland.Endpoint.packedLift accepted

end Chart.Latitude.Dawn.Rise1334
end
end N18.Interpolation.LabelLaw.Ball
