import N18.Radial.ChartFirstInlandSweep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep2
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Cruise.row 12 5 40 24 3]

theorem accepted : Arch.verified 58500 60000 999988 999997 true rows = true := by
  native_decide

theorem done : Area.Done 999988 999997 58500 60000 := Arch.lift accepted

end Chart.First.Inland.Sweep2
end
end N18.Interpolation.LabelLaw.Ball
