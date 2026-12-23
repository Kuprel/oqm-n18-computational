import N18.Radial.ChartFirstInlandRapid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep10
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Cruise.row 120 5 40 24 3,
   Cruise.row 150 5 40 24 3,
   Cruise.row 185 5 40 24 3]

theorem accepted : Arch.full 48000 54000 999815 999910 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999815 999910 48000 54000 := Arch.fullLift accepted

end Chart.First.Inland.Sweep10
end
end N18.Interpolation.LabelLaw.Ball
