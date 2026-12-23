import N18.Radial.ChartFirstInlandChoose

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep31A
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Arch.calm 28 5 44 26 4,
   Arch.calm 54 5 44 26 4,
   Arch.calm 90 5 44 26 4]

theorem accepted : Endpoint.decideRows 12000 15000 999910 999988 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999910 999988 12000 15000 := Endpoint.decideRowsLift accepted

end Chart.First.Inland.Sweep31A
end
end N18.Interpolation.LabelLaw.Ball
