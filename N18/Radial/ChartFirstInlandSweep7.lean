import N18.Radial.ChartFirstInlandRapid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep7
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Cruise.row 28 5 40 24 3,
   Cruise.row 54 5 40 24 3,
   Cruise.row 90 5 40 24 3]

theorem accepted : Arch.full 54000 57000 999910 999988 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999910 999988 54000 57000 := Arch.fullLift accepted

end Chart.First.Inland.Sweep7
end
end N18.Interpolation.LabelLaw.Ball
