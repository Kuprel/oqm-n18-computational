import N18.Radial.ChartTinyPolar

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Pole.Grid

def slice (C : Circle) (b : Bool) (l u : ℚ) (n : ℕ) : List Zone :=
  let row (i : ℕ) := l + i*(u-l)/n
  (List.range n).map fun i => ⟨C,b,row i,row (i+1)⟩

def north :=
  slice .axis true 0 (51/1000) 131 ++
  slice .axis true (51/1000) (19/200) 113 ++
  slice .axis true (19/200) (31/200) 16 ++
  slice .axis true (31/200) (23/100) 20 ++
  slice .axis true (23/100) (7/20) 31 ++
  slice .axis true (7/20) (11/20) 52 ++
  slice .axis true (11/20) (81/100) 67 ++
  slice .axis true (81/100) 1 49

def south :=
  slice .axis false 0 (1/6) 427 ++
  (List.range 5).flatMap (fun i => slice .axis false ((i+1:ℚ)/6) ((i+2:ℚ)/6) 43)

def mixed (b : Bool) :=
  slice .zero b 0 (3/100) (if b then 77 else 8) ++
  slice .zero b (3/100) (1/4) 57 ++
  slice .half b (1/4) (1/2) 64 ++
  slice .half b (1/2) (71/100) 54 ++
  slice .outer b (71/100) (37/40) 56 ++
  slice .outer b (37/40) 1 20

def chart := north ++ south ++ mixed true ++ mixed false

def bids (a b c d e f : ℚ) : Vector := ![a,b,c,2,2,2,2,2,2,d,e,2,2,2,2,2,
  f,1/100000000,2,2,2,2]

def base : Run := ⟨16,bids (946/10000) (3408/10000) (3459/10000) (208/1000)
  (1017/10000) (7823/10000000),chart⟩
def inner : Run := ⟨14,bids (513/10000) (2824/10000) (2711/10000) (1491/10000)
  (645/10000) (128/10000000),chart⟩
def outer : Run := ⟨14,bids (237/10000) (4372/10000) (322/1000) (2371/10000)
  (918/10000) (1599/1000000),chart⟩

end Pole.Grid

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
