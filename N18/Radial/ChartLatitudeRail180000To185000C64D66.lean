import N18.Radial.ChartTinyArchSurf
import N18.Radial.ChartTinyArchMistRows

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

def rail180000To185000C64D66Path : List RunRow := [surfRow 181000 10 70 30 0, surfRow 182000 10 70 30 0, surfRow 183000 10 70 30 0, surfRow 184000 10 70 30 0, surfRow 185000 10 70 30 0]

theorem rail180000To185000C64D66 : (policyLow (64) (66)).mistRows (3) (initial 90) [⟨narrowsWarm,narrowsDiagonal 0,narrowsSegments⟩,⟨surfWarm,surfDiagonal 0,surfSegments⟩,⟨capeWarm,capeDiagonal 0,capeSegments⟩] (180000) (185000) rail180000To185000C64D66Path = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
