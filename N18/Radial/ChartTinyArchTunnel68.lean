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

def tunnelPath68 : List RunRow := [shoalRow 8585 8 72 20 0, shoalRow 8670 8 72 20 0, shoalRow 8750 8 72 20 0]


theorem tunnel68 : (policy (68) (70)).byPairs (initial 250) (8500) (8750) tunnelPath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
