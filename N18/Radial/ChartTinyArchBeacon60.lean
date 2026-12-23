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

def beaconPath60 : List RunRow := [cinderRow 4440 7 52 44 2, cinderRow 4610 7 52 44 2, cinderRow 4780 7 52 44 2]


theorem beacon60 : (policy (60) (62)).coveredBy (initial 150) (4280) (4780) beaconPath60 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
