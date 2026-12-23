import N18.Radial.ChartTinyArchSpray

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

def driftPath66 : List RunRow := [spray 4000 7 62 48 2, spray 4060 7 62 48 2, spray 4120 7 62 48 2]


theorem drift66 : (policy (66) (68)).faster (3940) (4120) driftPath66 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
