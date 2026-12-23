import N18.Radial.ChartCurvatureBins

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

structure Sweep where
  d : ℚ
  c0 : ℚ
  c1 : ℚ
  t0 : ℚ
  t1 : ℚ
  m : ℕ
  n : ℕ
  cap : ℚ
  tilt : Bool

namespace Sweep
variable (S : Sweep)

def lat (i : ℕ) : ℚ := 2*(i:ℚ)*S.m/((i:ℚ)^2+(S.m:ℚ)^2)
def bias (j : ℕ) : ℚ := S.c0+(S.c1-S.c0)*j/S.n

def piece (i j : ℕ) := makeRect S.d (S.bias j) (S.bias (j+1)) (S.lat i) (S.lat (i+1))

def lane (M : Fast.Two Metric) (i : ℕ) : Bool :=
  if S.lat (i+1) < S.t0 ∨ S.t1 < S.lat i then true
  else (List.range S.n).all fun j =>
    let X := S.piece i j
    X.valid && decide (X.ceiling S.tilt M ≤ (Fixed.Series.coefficient S.cap).a)

def check (M : Fast.Two Metric) : Bool :=
  decide (0 < S.m ∧ 0 < S.n ∧ S.lat 0 ≤ S.t0 ∧ S.t1 ≤ S.lat S.m ∧
    S.bias 0 ≤ S.c0 ∧ S.c1 ≤ S.bias S.n) &&
    (List.range S.m).all (S.lane M)

end Sweep

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
