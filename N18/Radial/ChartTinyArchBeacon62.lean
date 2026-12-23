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

def beaconPath62 : List RunRow := [cinderRow 4400 7 52 44 1, cinderRow 4520 7 52 44 1, cinderRow 4650 7 52 44 1, cinderRow 4780 7 52 44 1]


theorem beacon62 : (policy (62) (64)).coveredBy (initial 150) (4280) (4780) beaconPath62 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
