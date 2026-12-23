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

def foamPath64 : List RunRow := [rippleRow 6150 7 60 44 1, rippleRow 6300 7 60 44 1, rippleRow 6450 7 60 44 1]


theorem foam64 : (policy (64) (66)).coveredBy (initial 200) (6000) (6450) foamPath64 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
