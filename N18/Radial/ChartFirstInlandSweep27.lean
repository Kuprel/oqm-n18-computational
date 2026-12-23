import N18.Radial.ChartFirstInlandWarm

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep27
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Arch.calm 2 5 44 26 2,
   Arch.calm 6 5 44 26 1,
   Arch.calm 12 5 44 26 1]

theorem accepted : Endpoint.packed 18000 24000 999988 1000000 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999988 1000000 18000 24000 := Endpoint.packedLift accepted

end Chart.First.Inland.Sweep27
end
end N18.Interpolation.LabelLaw.Ball
