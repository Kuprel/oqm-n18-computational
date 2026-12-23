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

def dunePath60 : List RunRow := [row 1000 5 40 30 1, row 1160 6 36 34 2]


theorem dune60 : (policy (60) (62)).check (880) (1160) dunePath60 = true := by native_decide

theorem dune62 : (policy (62) (64)).check (880) (1160) dunePath60 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
