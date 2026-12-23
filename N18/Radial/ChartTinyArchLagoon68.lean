import N18.Radial.ChartTinyArchLedge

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

def lagoonPath68 : List RunRow := [ledgeRow 9150 8 62 18 0, ledgeRow 9300 8 62 18 0]


theorem lagoon68 : (policy (68) (70)).coveredReduced (initial 240) (800/1000) ledgeSegments (9000) (9300) lagoonPath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
