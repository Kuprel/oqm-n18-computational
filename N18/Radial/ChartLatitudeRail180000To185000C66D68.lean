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

open Starter

def gridrail180000To185000C66D68 (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+2) 7 0 (1/1250) ++ pieces (n+1) (h/6) (1/1250) (1/250) ++ pieces (n+1) (h/5) (1/250) (3/250) ++ pieces n (h/4) (3/250) (3/100) ++ pieces (n-2) (h/4) (3/100) (9/200) ++ pieces (n-3) (h/3) (9/200) (9/100) ++
      pieces (n-3) 30 (9/100) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/100) ++ pieces (n+1) (h/4) (1/100) (3/100) ++ pieces (n-1) (h/3) (3/100) (1/20) ++
      pieces (n-2) (h/2) (1/20) (9/100) ++ pieces 4 30 (9/100) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 4 4 0 (1/40) ++ pieces 3 5 (1/40) (1/20) ++
      pieces 2 15 (1/20) B.span


def steprail180000To185000C66D68 (b : ℚ) (n h j k : ℕ) : RunRow := ⟨b,gridrail180000To185000C66D68 n h,j,k,surfWarm⟩


def rail180000To185000C66D68Path : List RunRow := [steprail180000To185000C66D68 181000 10 72 30 1, steprail180000To185000C66D68 182000 10 72 30 1, steprail180000To185000C66D68 183000 10 72 30 1, steprail180000To185000C66D68 184000 10 72 30 1, steprail180000To185000C66D68 185000 10 72 30 1]

theorem rail180000To185000C66D68 : (policyLow (66) (68)).mistRows (3) (initial 90) [⟨narrowsWarm,narrowsDiagonal 0,narrowsSegments⟩,⟨surfWarm,surfDiagonal 0,surfSegments⟩,⟨capeWarm,capeDiagonal 0,capeSegments⟩] (180000) (185000) rail180000To185000C66D68Path = true := by native_decide

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
