import N18.Radial.ChartFirstInlandRapid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Rise1211
open Tiny.Arch


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def steps : List RunRow :=
  [Cruise.row 4 5 40 24 3,
   Cruise.row 13 5 40 24 3,
   Cruise.row 29 5 40 24 3,
   Cruise.row 50 5 40 24 3]

theorem accepted : First.Inland.Arch.full 145 210 999950 1000000 true steps = true := by
  native_decide

theorem done : Done 999950 1000000 145 210 := First.Inland.Arch.fullLift accepted

end Chart.Latitude.Dawn.Rise1211
end
end N18.Interpolation.LabelLaw.Ball
