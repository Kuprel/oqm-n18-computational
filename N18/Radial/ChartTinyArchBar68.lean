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

def barPath68 : List RunRow := [shoalRow 8100 8 66 18 0, shoalRow 8200 8 66 18 0, shoalRow 8300 8 66 18 0, shoalRow 8400 8 66 18 0, shoalRow 8500 8 66 18 0]


theorem bar68 : (policy (68) (70)).byPairs (initial 250) (8000) (8500) barPath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
