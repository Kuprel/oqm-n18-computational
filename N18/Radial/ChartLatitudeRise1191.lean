import N18.Radial.ChartFirstInlandRapid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Rise1191
open Tiny.Arch


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def steps : List RunRow :=
  [Cruise.row 4 5 40 24 3,
   Cruise.row 13 5 40 24 3,
   Cruise.row 29 5 40 24 3,
   Cruise.row 51 5 40 24 3,
   Cruise.row 78 5 40 24 3,
   Cruise.row 110 5 40 24 3,
   Cruise.row 150 5 40 24 3]

theorem accepted : First.Inland.Arch.full 2700 3400 999850 1000000 true steps = true := by
  native_decide

theorem done : Done 999850 1000000 2700 3400 := First.Inland.Arch.fullLift accepted

end Chart.Latitude.Dawn.Rise1191
end
end N18.Interpolation.LabelLaw.Ball
