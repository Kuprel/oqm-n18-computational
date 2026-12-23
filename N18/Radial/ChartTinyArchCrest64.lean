import N18.Radial.ChartTinyArchCinder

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

def crestPath64 : List RunRow := [cinderRow 5730 7 58 44 2, cinderRow 5860 7 58 44 2, cinderRow 6000 7 58 44 2]


theorem crest64 : (policy (64) (66)).coveredBy (initial 200) (5600) (6000) crestPath64 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
