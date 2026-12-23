import N18.Radial.ChartFirstInlandFees

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Rise1395
open Tiny.Arch


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def steps : List RunRow :=
  [Cruise.row 810 5 48 28 4,
   Cruise.row 890 5 48 28 4,
   Cruise.row 970 6 52 32 4,
   Cruise.row 1050 6 54 35 4,
   Cruise.row 1125 6 54 35 4,
   Cruise.row 1200 6 54 35 4]

theorem accepted : First.Inland.Endpoint.feeRows 36 48 998800 999265 true steps = true := by
  native_decide

theorem done : Done 998800 999265 36 48 := First.Inland.Endpoint.feeRowsLift accepted

end Chart.Latitude.Dawn.Rise1395
end
end N18.Interpolation.LabelLaw.Ball
