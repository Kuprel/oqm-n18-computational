import N18.Radial.ChartTinyArchRipple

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

def foamPath68 : List RunRow := [rippleRow 6090 7 64 44 2, rippleRow 6180 7 64 44 2, rippleRow 6270 7 64 44 2, rippleRow 6360 7 64 44 2, rippleRow 6450 7 64 44 2]


theorem foam68 : (policy (68) (70)).coveredBy (initial 200) (6000) (6450) foamPath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
