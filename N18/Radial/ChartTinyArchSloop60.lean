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

def sloopPath60 : List RunRow := [keel 1660 7 56 44 1, keel 1710 7 56 44 1, keel 1760 7 56 44 1, keel 1810 7 56 44 1]


theorem sloop60 : (policy (60) (62)).faster (1610) (1810) sloopPath60 = true := by native_decide

theorem sloop62 : (policy (62) (64)).faster (1610) (1810) sloopPath60 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
