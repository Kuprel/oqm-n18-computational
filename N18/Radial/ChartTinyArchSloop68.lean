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

def sloopPath68 : List RunRow := [sail 1650 7 56 44 0, sail 1690 7 56 44 0, sail 1730 7 56 44 0, sail 1770 7 56 44 0, sail 1810 7 56 44 0]


theorem sloop68 : (policy (68) (70)).faster (1610) (1810) sloopPath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
