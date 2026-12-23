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

def tunnelEdgePath68 : List RunRow := [shoalRow 8835 9 64 17 0, shoalRow 8920 9 64 17 0, shoalRow 9000 9 64 17 0]


theorem tunnelEdge68 : (policy (68) (70)).byPairs (initial 250) (8750) (9000) tunnelEdgePath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
