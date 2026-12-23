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

def bayPath68 : List RunRow := [shoalRow 7640 8 64 18 0, shoalRow 7760 8 64 18 0, shoalRow 7880 8 64 18 0, shoalRow 8000 8 64 18 0]


theorem bay68 : (policy (68) (70)).byPairs (initial 230) (7520) (8000) bayPath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
