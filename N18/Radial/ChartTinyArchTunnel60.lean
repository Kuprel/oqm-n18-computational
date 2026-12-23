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

def tunnelPath60 : List RunRow := [shoalRow 8625 8 70 21 0, shoalRow 8750 8 70 21 0, shoalRow 8875 8 70 21 0, shoalRow 9000 8 70 21 0]


theorem tunnel60 : (policy (60) (62)).byPairs (initial 250) (8500) (9000) tunnelPath60 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
