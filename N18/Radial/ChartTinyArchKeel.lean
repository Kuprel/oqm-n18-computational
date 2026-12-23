import N18.Radial.ChartTinyArchSail

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Cruise
open Starter (pieces)
def keelGrid (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces n h 0 (1/50) ++ pieces (n-1) (h/2) (1/50) (1/25) ++
      pieces (n-2) h (1/25) (1/10) ++ pieces 1 24 (1/10) (3/10) ++ pieces 0 40 (3/10) 1
    else pieces n (h/2) 0 (1/100) ++ pieces (n-1) (h/2) (1/100) (1/40) ++
      pieces (n-2) h (1/40) (3/40) ++ pieces 1 22 (3/40) (3/10) ++ pieces 0 30 (3/10) 1
  else
    pieces 5 7 0 (1/150) ++ pieces 2 6 (1/150) (3/100) ++
      pieces 0 24 (3/100) B.span

def keel (b : ℚ) (n h j k : ℕ) : RunRow := ⟨b,keelGrid n h,j,k,hot⟩

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
