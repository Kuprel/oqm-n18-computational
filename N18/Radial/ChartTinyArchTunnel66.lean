import N18.Radial.ChartTinyArchShoal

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

def tunnelPath66 : List RunRow := [shoalRow 8600 8 76 22 0, shoalRow 8700 8 76 22 0, shoalRow 8800 8 76 22 0, shoalRow 8900 8 76 22 0, shoalRow 9000 8 76 22 0]


theorem tunnel66 : (policy (66) (68)).byPairs (initial 250) (8500) (9000) tunnelPath66 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
