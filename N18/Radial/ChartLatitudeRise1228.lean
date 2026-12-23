import N18.Radial.ChartFirstInlandRapid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Rise1228
open Tiny.Arch


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def steps : List RunRow :=
  [Cruise.row 235 5 40 24 3,
   Cruise.row 285 5 40 24 3,
   Cruise.row 345 5 40 24 3,
   Cruise.row 410 5 40 24 3]

theorem accepted : First.Inland.Arch.full 450 700 999590 999810 true steps = true := by
  native_decide

theorem done : Done 999590 999810 450 700 := First.Inland.Arch.fullLift accepted

end Chart.Latitude.Dawn.Rise1228
end
end N18.Interpolation.LabelLaw.Ball
