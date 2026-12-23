import N18.Radial.ChartTinyArchBlaze
import N18.Radial.ChartTinyArchPairRows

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

def bayPath60 : List RunRow := [fireRow 7760 8 56 18 0, fireRow 8000 8 56 18 0]


theorem bay60 : (policy (60) (62)).byPairs (initial 230) (7520) (8000) bayPath60 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
