import N18.Radial.ChartTinyArchHorizon
import N18.Radial.ChartTinyArchStarter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Cruise
open Starter (pieces warm)

def slim (n h : ℕ) : Route := fun B =>
  if B.C = .axis then
    if B.b then pieces n (h/3) 0 (1/500) ++ pieces n (3*h) (1/500) (9/100) ++
      pieces 1 32 (9/100) (3/10) ++ pieces 0 40 (3/10) 1
    else pieces n (2*h) 0 (3/40) ++ pieces 1 22 (3/40) (3/10) ++ pieces 0 30 (3/10) 1
  else
    pieces 3 4 0 (1/500) ++ pieces 2 6 (1/500) (3/100) ++
      pieces 0 24 (3/100) B.span


def policy (l u : ℚ) := Belt.mk (l/1000) (u/1000) true

def row (b : ℚ) (n h j k : ℕ) : RunRow := ⟨b,slim n h,j,k,warm⟩

def launch : List RunRow := [12,28,54,90].map fun b => row b 4 36 18 1

end Cruise

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
