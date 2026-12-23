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

def lagoonPath64 : List RunRow := [shoalRow 9100 9 63 16 0, shoalRow 9200 9 63 16 0, shoalRow 9300 9 63 16 0]


theorem lagoon64 : (policy (64) (66)).byPairs (initial 245) (9000) (9300) lagoonPath64 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
