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

def quayPath64 : List RunRow := [tide 1870 7 60 44 1, tide 1930 7 60 44 1, tide 1990 7 60 44 1, tide 2050 7 60 44 1]


theorem quay64 : (policy (64) (66)).faster (1810) (2050) quayPath64 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
