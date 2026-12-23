import N18.Radial.ChartTinyCoastPaid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole

open Wing (Cell Grid)
namespace Coast

def range (l u : ℚ) (n : ℕ) : List Cell :=
  let row (i : ℕ) := l + i*(u-l)/n
  (List.range n).map fun i => ⟨row i,row (i+1)⟩

def cells (B : Ring) : List Cell :=
  if B.C = .axis then
    if B.b then range 0 (19/200) 456 ++ range (19/200) 1 256
    else range 0 (3/40) 360 ++ range (3/40) 1 256
  else if B.C = .zero ∧ B.b then
    range 0 (3/100) 144 ++ range (3/100) (1/4) 64
  else range 0 B.span 80

def weights : Vector :=
  ![52/1000,44/100,18/100,1,1,1,1,1,1,
     28/100,34/100,1,1,1,1,1,14/1000,1/10000000,
     1/10000000,1/10000000,1/10000000,1/10000000]

def bids : Vector :=
  ![376/1000,694/1000,779/1000,2,2,2,2,2,2,
    603/1000,195/1000,2,2,2,2,2,162/1000,1,
    1,1,1,1]

def setup : Job := ⟨⟨0,16/1000,93/100,69/1000,1/1000⟩,cells,14,bids,weights⟩

end Coast
end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
