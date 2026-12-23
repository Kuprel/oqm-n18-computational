import N18.Radial.ChartFirstInlandRapid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep9
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Cruise.row 3 5 40 24 3,
   Cruise.row 12 5 40 24 3]

theorem accepted : Arch.full 54000 55500 999988 1000000 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999988 1000000 54000 55500 := Arch.fullLift accepted

end Chart.First.Inland.Sweep9
end
end N18.Interpolation.LabelLaw.Ball
