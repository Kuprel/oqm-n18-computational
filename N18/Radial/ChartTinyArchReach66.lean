import N18.Radial.ChartTinyArchCinder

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

def reachPath66 : List RunRow := [cinderRow 5280 7 56 44 2, cinderRow 5380 7 56 44 2, cinderRow 5490 7 56 44 2, cinderRow 5600 7 56 44 2]


theorem reach66 : (policy (66) (68)).coveredBy (initial 200) (5180) (5600) reachPath66 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
