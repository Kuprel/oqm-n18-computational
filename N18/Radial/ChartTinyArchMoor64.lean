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

def moorPath64 : List RunRow := [tide 2480 7 58 44 2, tide 2560 7 58 44 2, tide 2640 7 58 44 2, tide 2720 7 58 44 2, tide 2800 7 58 44 2]


theorem moor64 : (policy (64) (66)).faster (2400) (2800) moorPath64 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
