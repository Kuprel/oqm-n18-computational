import N18.Radial.ChartTinyArchEstuary
import N18.Radial.ChartTinyArchJetRows

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Cruise
open Starter

def canalGrid (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces (n+1) (h/6) 0 (1/400) ++ pieces n (h/3) (1/400) (3/250) ++ pieces (n-1) (h/3) (3/250) (3/100) ++ pieces (n-2) (h/4) (3/100) (9/200) ++ pieces (n-3) (h/3) (9/200) (9/100) ++
      pieces (n-3) 30 (9/100) (9/50) ++ pieces 4 22 (9/50) (3/10) ++ pieces 3 40 (3/10) 1
    else pieces (n+1) (h/6) 0 (1/250) ++ pieces n (h/2) (1/250) (3/125) ++ pieces (n-1) (h/3) (3/125) (1/20) ++
      pieces (n-2) (h/2) (1/20) (9/100) ++ pieces 4 30 (9/100) (3/10) ++ pieces 3 30 (3/10) 1
  else
    pieces 4 4 0 (1/40) ++ pieces 3 5 (1/40) (1/20) ++
      pieces 2 15 (1/20) B.span


def canalRow (b : ℚ) (n h j k : ℕ) : RunRow := ⟨b,canalGrid n h,j,k,estuaryWarm⟩

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
