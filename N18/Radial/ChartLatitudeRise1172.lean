import N18.Radial.ChartLatitudeDawn

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.Dawn.Rise1172
open Tiny.Arch


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def steps : List RunRow :=
  [Cruise.row 185 5 40 24 3]

theorem accepted : First.Inland.Arch.verified 4000 5000 999815 999850 true steps = true := by
  native_decide

theorem done : Done 999815 999850 4000 5000 := lift accepted

end Chart.Latitude.Dawn.Rise1172
end
end N18.Interpolation.LabelLaw.Ball
