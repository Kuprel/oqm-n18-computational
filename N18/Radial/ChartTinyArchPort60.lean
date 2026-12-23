import N18.Radial.ChartTinyArchSail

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

def portPath60 : List RunRow := [sail 1430 7 48 40 1, sail 1490 7 48 40 1]


theorem port60 : (policy (60) (62)).faster (1370) (1490) portPath60 = true := by native_decide

theorem port62 : (policy (62) (64)).faster (1370) (1490) portPath60 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
