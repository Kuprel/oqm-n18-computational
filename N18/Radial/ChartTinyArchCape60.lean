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

def capePath60 : List RunRow := [rippleRow 6580 7 62 44 2, rippleRow 6720 7 62 44 2, rippleRow 6860 7 62 44 2, rippleRow 7000 7 62 44 2]


theorem cape60 : (policy (60) (62)).coveredBy (initial 200) (6450) (7000) capePath60 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
