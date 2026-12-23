import N18.Radial.ChartTinyArchCruise

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Cruise
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def windPath60 : List RunRow := [row 550 4 36 18 1, row 650 4 36 20 1, row 760 5 38 26 1, row 880 5 40 28 1]


theorem wind60 : (policy (60) (62)).check (460) (880) windPath60 = true := by native_decide

theorem wind62 : (policy (62) (64)).check (460) (880) windPath60 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
