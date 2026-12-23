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

def barPath62 : List RunRow := [shoalRow 8167 8 60 18 0, shoalRow 8334 8 60 18 0, shoalRow 8500 8 60 18 0]


theorem bar62 : (policy (62) (64)).byPairs (initial 250) (8000) (8500) barPath62 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
