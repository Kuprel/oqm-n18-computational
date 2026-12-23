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

def beaconPath68 : List RunRow := [cinderRow 4380 7 54 44 2, cinderRow 4480 7 54 44 2, cinderRow 4580 7 54 44 2, cinderRow 4680 7 54 44 2, cinderRow 4780 7 54 44 2]


theorem beacon68 : (policy (68) (70)).coveredBy (initial 150) (4280) (4780) beaconPath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
