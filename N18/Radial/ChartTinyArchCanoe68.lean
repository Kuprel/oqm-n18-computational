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

def canoePath68 : List RunRow := [flow 3500 7 54 44 2, flow 3600 7 54 44 2, flow 3700 7 54 44 2]


theorem canoe68 : (policy (68) (70)).faster (3400) (3700) canoePath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
