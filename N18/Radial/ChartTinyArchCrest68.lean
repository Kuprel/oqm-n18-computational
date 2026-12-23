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

def crestPath68 : List RunRow := [rippleRow 5700 7 60 44 1, rippleRow 5800 7 60 44 1, rippleRow 5900 7 60 44 1, rippleRow 6000 7 60 44 1]


theorem crest68 : (policy (68) (70)).coveredBy (initial 200) (5600) (6000) crestPath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
