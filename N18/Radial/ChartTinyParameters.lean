import N18.Radial.ChartTinyNativeVerdict

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

namespace Sliver

def range (l u : ℚ) (n : ℕ) : List Cell :=
  let row (i : ℕ) := l + i*(u-l)/n
  (List.range n).map fun i => ⟨row i,row (i+1)⟩

def cells (B : Ring) : List Cell :=
  if B.C = .axis then
    if B.b then range 0 (19/200) 486 ++ range (19/200) 1 256
    else range 0 (3/40) 384 ++ range (3/40) 1 256
  else if B.C = .zero ∧ B.b then
    range 0 (3/100) 154 ++ range (3/100) (1/4) 64
  else range 0 B.span 80

def bids : Vector :=
  ![667/10000,2267/10000,2308/10000,2,2,2,2,2,2,
    1394/10000,698/10000,2,2,2,2,2,10465/10000000,1/100000000,
    1/100000000,1/100000000,1/100000000,1/100000000]

def setup : Job :=
  ⟨⟨999964/1000000,1,499999/500000⟩,cells,16,bids⟩

end Sliver

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
