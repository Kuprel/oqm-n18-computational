import N18.Radial.ChartFirstInlandPacked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep12
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Cruise.row 3 5 40 24 3,
   Cruise.row 12 5 40 24 3]

theorem accepted : Endpoint.packed 51000 54000 999988 1000000 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999988 1000000 51000 54000 := Endpoint.packedLift accepted

end Chart.First.Inland.Sweep12
end
end N18.Interpolation.LabelLaw.Ball
