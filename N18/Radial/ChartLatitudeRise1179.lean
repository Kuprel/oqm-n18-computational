import N18.Radial.ChartLatitudeDawnTop

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Rise1179
open Tiny.Arch


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def steps : List RunRow :=
  [Cruise.row 5 5 40 24 3,
   Cruise.row 16 5 40 24 3,
   Cruise.row 36 5 40 24 3,
   Cruise.row 63 5 40 24 3,
   Cruise.row 95 5 40 24 3,
   Cruise.row 138 5 40 24 3,
   Cruise.row 185 5 40 24 3]

theorem accepted : full 1000 1300 999815 1000000 true steps = true := by
  native_decide

theorem done : Done 999815 1000000 1000 1300 := fullLift accepted

end Chart.Latitude.Dawn.Rise1179
end
end N18.Interpolation.LabelLaw.Ball
