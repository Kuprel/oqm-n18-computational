import N18.Radial.ChartFirstInlandRapid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Rise1198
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
   Cruise.row 150 5 40 24 3,
   Cruise.row 185 5 40 24 3]

theorem accepted : First.Inland.Arch.full 5000 5300 999815 1000000 true steps = true := by
  native_decide

theorem done : Done 999815 1000000 5000 5300 := First.Inland.Arch.fullLift accepted

end Chart.Latitude.Dawn.Rise1198
end
end N18.Interpolation.LabelLaw.Ball
