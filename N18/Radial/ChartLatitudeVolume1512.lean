import N18.Radial.ChartLatitudeScaleWalk

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Volume1512
open Tiny.Arch


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def steps : List RunRow :=
  [Cruise.row 4 5 40 24 3,
   Cruise.row 13 5 40 24 3,
   Cruise.row 29 5 40 24 3,
   Cruise.row 50 5 40 24 3,
   Cruise.row 82 5 40 24 3,
   Cruise.row 127 5 40 24 3,
   Cruise.row 182 5 40 24 3,
   Cruise.row 239 5 40 24 3,
   Cruise.row 300 5 40 24 3,
   Cruise.row 370 5 40 24 3,
   Cruise.row 450 5 40 24 3,
   Cruise.row 540 5 40 24 3,
   Cruise.row 635 5 40 24 3,
   Cruise.row 735 5 40 24 3,
   Cruise.row 810 6 56 36 4,
   Cruise.row 890 6 56 36 4,
   Cruise.row 970 7 58 37 4,
   Cruise.row 1050 7 60 40 4,
   Cruise.row 1125 7 60 40 4,
   Cruise.row 1200 7 60 40 4]

theorem accepted : scaled 0 2 998800 1000000 true steps = true := by
  native_decide

theorem done : Done 998800 1000000 0 2 := scaledLift accepted

end Chart.Latitude.Dawn.Volume1512
end
end N18.Interpolation.LabelLaw.Ball
