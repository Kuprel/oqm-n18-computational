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

def rail205000To210000C67D68Path : List RunRow := [surfRow 206666 9 60 22 0, surfRow 208333 9 60 22 0, surfRow 210000 9 60 22 0]

theorem rail205000To210000C67D68 : (policyLow (67) (68)).saltRows (2) (initial 90) [⟨narrowsWarm,narrowsDiagonal 0,narrowsSegments⟩,⟨surfWarm,surfDiagonal 0,surfSegments⟩,⟨capeWarm,capeDiagonal 0,capeSegments⟩] (205000) (210000) rail205000To210000C67D68Path = true := by
  rw [← Belt.moorRows_eq]
  native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
