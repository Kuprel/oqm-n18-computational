import N18.Radial.ChartTinyArchKeel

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

def quayPath68 : List RunRow := [keel 1850 7 58 44 2, keel 1890 7 58 44 2, keel 1930 7 58 44 2, keel 1970 7 58 44 2, keel 2010 7 58 44 2, keel 2050 7 58 44 2]


theorem quay68 : (policy (68) (70)).faster (1810) (2050) quayPath68 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
