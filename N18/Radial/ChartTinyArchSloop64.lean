import N18.Radial.ChartTinyArchKeel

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

def sloopPath64 : List RunRow := [keel 1660 7 58 44 1, keel 1710 7 58 44 1, keel 1760 7 58 44 1, keel 1810 7 58 44 1]


theorem sloop64 : (policy (64) (66)).faster (1610) (1810) sloopPath64 = true := by native_decide

theorem sloop66 : (policy (66) (68)).faster (1610) (1810) sloopPath64 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
