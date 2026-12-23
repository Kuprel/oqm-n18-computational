import N18.Radial.ChartTinyArchBlaze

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

def conePath68 : List RunRow := [fireRow 7130 8 60 18 0, fireRow 7260 8 60 18 0, fireRow 7390 8 60 18 0, fireRow 7520 8 60 18 0]


theorem cone68 : (policy (68) (70)).coveredBy (initial 230) (7000) (7520) conePath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
