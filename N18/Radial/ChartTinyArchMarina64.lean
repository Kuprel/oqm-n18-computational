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

def marinePath64 : List RunRow := [sail 1530 7 56 44 1, sail 1570 7 56 44 1, sail 1610 7 56 44 1]


theorem marine64 : (policy (64) (66)).faster (1490) (1610) marinePath64 = true := by native_decide

theorem marine66 : (policy (66) (68)).faster (1490) (1610) marinePath64 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
