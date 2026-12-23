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

def rail185000To195000C60D62Path : List RunRow := [surfRow 186666 10 66 26 1, surfRow 188333 10 66 26 1, surfRow 190000 10 66 26 1, surfRow 191666 10 66 26 1, surfRow 193333 10 66 26 1, surfRow 195000 10 66 26 1]

theorem rail185000To195000C60D62 : (policyLow (60) (62)).saltRows (3) (initial 90) [⟨narrowsWarm,narrowsDiagonal 0,narrowsSegments⟩,⟨surfWarm,surfDiagonal 0,surfSegments⟩,⟨capeWarm,capeDiagonal 0,capeSegments⟩] (185000) (195000) rail185000To195000C60D62Path = true := by
  rw [← Belt.moorRows_eq]
  native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
