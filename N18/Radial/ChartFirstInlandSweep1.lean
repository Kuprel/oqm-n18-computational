import N18.Radial.ChartFirstInlandSweep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep1
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Cruise.row 185 5 40 24 3]

theorem accepted : Arch.verified 54000 60000 999815 999850 true rows = true := by
  native_decide

theorem done : Area.Done 999815 999850 54000 60000 := Arch.lift accepted

end Chart.First.Inland.Sweep1
end
end N18.Interpolation.LabelLaw.Ball
