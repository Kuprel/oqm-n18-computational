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

def rail185000To205000C62D64Path : List RunRow := [surfRow 187500 9 60 22 0, surfRow 190000 9 60 22 0, surfRow 192500 9 60 22 0, surfRow 195000 9 60 22 0, surfRow 197500 9 60 22 0, surfRow 200000 9 60 22 0, surfRow 202500 9 60 22 0, surfRow 205000 9 60 22 0]

theorem rail185000To205000C62D64 : (policyLow (62) (64)).saltRows (2) (initial 90) [⟨narrowsWarm,narrowsDiagonal 0,narrowsSegments⟩,⟨surfWarm,surfDiagonal 0,surfSegments⟩,⟨capeWarm,capeDiagonal 0,capeSegments⟩] (185000) (205000) rail185000To205000C62D64Path = true := by
  rw [← Belt.moorRows_eq]
  native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
