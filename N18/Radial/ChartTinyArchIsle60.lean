import N18.Radial.ChartTinyArchFlow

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

def islePath60 : List RunRow := [flow 3000 7 54 44 1, flow 3200 7 54 44 1, flow 3400 7 54 44 1]


theorem isle60 : (policy (60) (62)).faster (2800) (3400) islePath60 = true := by native_decide

theorem isle62 : (policy (62) (64)).faster (2800) (3400) islePath60 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
