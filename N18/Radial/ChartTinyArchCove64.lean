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

def covePath64 : List RunRow := [row 1325 6 48 40 2, row 1370 6 48 40 2]


theorem cove64 : (policy (64) (66)).check (1280) (1370) covePath64 = true := by native_decide

theorem cove66 : (policy (66) (68)).check (1280) (1370) covePath64 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
