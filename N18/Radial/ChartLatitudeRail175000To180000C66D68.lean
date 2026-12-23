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

def rail175000To180000C66D68Path : List RunRow := [surfRow 176250 9 60 28 0, surfRow 177500 9 60 28 0, surfRow 178750 9 60 28 0, surfRow 180000 9 60 28 0]

theorem rail175000To180000C66D68 : (policyLow (66) (68)).mistRows (3) (initial 90) [⟨narrowsWarm,narrowsDiagonal 0,narrowsSegments⟩,⟨surfWarm,surfDiagonal 0,surfSegments⟩,⟨capeWarm,capeDiagonal 0,capeSegments⟩] (175000) (180000) rail175000To180000C66D68Path = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
