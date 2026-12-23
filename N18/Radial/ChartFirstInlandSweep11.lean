import N18.Radial.ChartFirstInlandPacked

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep11
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Cruise.row 28 5 40 24 3,
   Cruise.row 54 5 40 24 3,
   Cruise.row 90 5 40 24 3]

theorem accepted : Endpoint.packed 48000 54000 999910 999988 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999910 999988 48000 54000 := Endpoint.packedLift accepted

end Chart.First.Inland.Sweep11
end
end N18.Interpolation.LabelLaw.Ball
