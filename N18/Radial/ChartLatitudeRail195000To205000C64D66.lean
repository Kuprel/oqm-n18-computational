import N18.Radial.ChartTinyArchSurf
import N18.Radial.ChartTinyArchMoorSalt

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

def rail195000To205000C64D66Path : List RunRow := [surfRow 196666 9 60 28 0, surfRow 198333 9 60 28 0, surfRow 200000 9 60 28 0, surfRow 201666 9 60 28 0, surfRow 203333 9 60 28 0, surfRow 205000 9 60 28 0]

theorem rail195000To205000C64D66 : (policyLow (64) (66)).saltRows (3) (initial 90) [⟨narrowsWarm,narrowsDiagonal 0,narrowsSegments⟩,⟨surfWarm,surfDiagonal 0,surfSegments⟩,⟨capeWarm,capeDiagonal 0,capeSegments⟩] (195000) (205000) rail195000To205000C64D66Path = true := by
  rw [← Belt.moorRows_eq]
  native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
