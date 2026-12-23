import N18.Radial.ChartTinyArchLedge
import N18.Radial.ChartTinyArchHarborRows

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

def havenPath64 : List RunRow := [ledgeRow 9475 8 62 18 0, ledgeRow 9650 8 62 18 0]


theorem haven64 : (policy (64) (66)).priced (initial 240) (800/1000) ledgeSegments (9300) (9650) havenPath64 = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
