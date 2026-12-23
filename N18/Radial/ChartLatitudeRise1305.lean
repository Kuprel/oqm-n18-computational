import N18.Radial.ChartFirstInlandPacked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Rise1305
open Tiny.Arch


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def steps : List RunRow :=
  [Cruise.row 82 5 40 24 3,
   Cruise.row 127 5 40 24 3,
   Cruise.row 182 5 40 24 3,
   Cruise.row 239 5 40 24 3,
   Cruise.row 300 5 40 24 3]

theorem accepted : First.Inland.Endpoint.packed 36 100 999700 999950 true steps = true := by
  native_decide

theorem done : Done 999700 999950 36 100 := First.Inland.Endpoint.packedLift accepted

end Chart.Latitude.Dawn.Rise1305
end
end N18.Interpolation.LabelLaw.Ball
