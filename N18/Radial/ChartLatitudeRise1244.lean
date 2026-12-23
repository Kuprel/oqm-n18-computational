import N18.Radial.ChartFirstInlandPacked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Rise1244
open Tiny.Arch


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def steps : List RunRow :=
  [Cruise.row 750 6 54 36 5,
   Cruise.row 822 6 54 36 5,
   Cruise.row 895 6 54 36 5,
   Cruise.row 968 6 54 36 5,
   Cruise.row 1036 6 54 36 5,
   Cruise.row 1105 6 54 36 5]

theorem accepted : First.Inland.Endpoint.packed 450 700 998895 999320 true steps = true := by
  native_decide

theorem done : Done 998895 999320 450 700 := First.Inland.Endpoint.packedLift accepted

end Chart.Latitude.Dawn.Rise1244
end
end N18.Interpolation.LabelLaw.Ball
