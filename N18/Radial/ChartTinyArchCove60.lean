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

def covePath60 : List RunRow := [row 1325 6 48 40 2, row 1370 6 48 40 2]


theorem cove60 : (policy (60) (62)).check (1280) (1370) covePath60 = true := by native_decide

theorem cove62 : (policy (62) (64)).check (1280) (1370) covePath60 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
