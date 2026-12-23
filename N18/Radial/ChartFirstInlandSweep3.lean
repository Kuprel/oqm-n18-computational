import N18.Radial.ChartLatitudeDawnTop

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First.Inland.Sweep3
open Tiny.Arch

set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def rows : List RunRow :=
  [Cruise.row 3 5 40 24 3]

theorem accepted : Latitude.Dawn.full 58500 60000 999997 1000000 true rows = true := by
  native_decide

theorem done : Latitude.Dawn.Done 999997 1000000 58500 60000 := Latitude.Dawn.fullLift accepted

end Chart.First.Inland.Sweep3
end
end N18.Interpolation.LabelLaw.Ball
