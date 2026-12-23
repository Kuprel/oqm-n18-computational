import N18.Radial.ChartTinyArchTide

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

def ferryPath68 : List RunRow := [tide 2120 7 58 44 1, tide 2190 7 58 44 1, tide 2260 7 58 44 1, tide 2330 7 58 44 1, tide 2400 7 58 44 1]


theorem ferry68 : (policy (68) (70)).faster (2050) (2400) ferryPath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
