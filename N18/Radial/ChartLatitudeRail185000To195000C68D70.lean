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

def rail185000To195000C68D70Path : List RunRow := [surfRow 187000 9 60 28 0, surfRow 189000 9 60 28 0, surfRow 191000 9 60 28 0, surfRow 193000 9 60 28 0, surfRow 195000 9 60 28 0]

theorem rail185000To195000C68D70 : (policyLow (68) (70)).saltRows (3) (initial 90) [⟨narrowsWarm,narrowsDiagonal 0,narrowsSegments⟩,⟨surfWarm,surfDiagonal 0,surfSegments⟩,⟨capeWarm,capeDiagonal 0,capeSegments⟩] (185000) (195000) rail185000To195000C68D70Path = true := by
  rw [← Belt.moorRows_eq]
  native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
