import N18.Radial.ChartFirstInlandWarm

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep28
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Arch.calm 22 5 42 26 2,
   Arch.calm 40 5 42 26 1,
   Arch.calm 63 5 42 26 1,
   Arch.calm 90 5 42 26 1]

theorem accepted : Endpoint.peel 18000 24000 999910 999988 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999910 999988 18000 24000 := Endpoint.peelLift accepted

end Chart.First.Inland.Sweep28
end
end N18.Interpolation.LabelLaw.Ball
