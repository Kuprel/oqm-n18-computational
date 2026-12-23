import N18.Radial.ChartFirstInlandTicks

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep36A
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Arch.calm 4 5 42 26 4,
   Arch.calm 13 5 42 26 4,
   Arch.calm 29 5 42 26 4,
   Arch.calm 51 5 42 26 4]

theorem accepted : Endpoint.tickRows 5000 6000 999949 1000000 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999949 1000000 5000 6000 := Endpoint.tickRowsLift accepted

end Chart.First.Inland.Sweep36A
end
end N18.Interpolation.LabelLaw.Ball
