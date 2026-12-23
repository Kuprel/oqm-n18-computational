import N18.Radial.ChartMidSummary
import N18.Radial.ChartMidMidpoint
import N18.Radial.ChartMidCellData

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

def tolerance (n : ℕ) := baseError + (n:ℝ)*tick

theorem tolerance_step (n : ℕ) : tolerance (n+1) = tolerance n + tick := by
  unfold tolerance
  push_cast
  ring

def Accurate (w : Site) (L : Strip) (P : Pane) (X : Summary) (n : ℕ) :=
  CellData w L P.region (matrixReal X.matrix) P.area (tolerance n)
    (real X.low) (real X.high)

theorem midpoint_error (A B : Matrix9) (i j : Fin 9) :
    |(matrixReal A i j + matrixReal B i j)/2 - matrixReal (midpoint9 A B) i j| ≤ tick := by
  have h := midpoint_near (Near.exact (get9 A i j)) (Near.exact (get9 B i j))
  rw [Near,zero_add,one_mul,abs_sub_comm] at h
  simpa only [matrixReal,midpoint9,get9,Fast.cache_ok] using h

theorem weighted_midpoint {A e x y z : ℝ} (hp : 0 < A)
    (h : |(x+y)/2-z| ≤ tick) :
    A/2*e + A/2*e + |A/2*x + A/2*y - A*z| ≤ A*(e+tick) := by
  rw [show A/2*x + A/2*y - A*z = A*((x+y)/2-z) by ring,
    abs_mul,abs_of_pos hp]
  linarith only [mul_le_mul_of_nonneg_left h hp.le]

theorem Accurate.join {P : Pane} {L : Strip} {w : Site} {n : ℕ} {X Y : Summary}
    (s : Bool) (p : P.Good) (h : Accurate w L (P.lower s) X n)
    (g : Accurate w L (P.upper s) Y n) : Accurate w L P (X.join Y) (n+1) := by
  unfold Accurate at h g ⊢
  rw [Summary.join,← Pane.reunion p s,real_mono.map_min,real_mono.map_max,tolerance_step]
  have ht : 0 ≤ tick := tick_pos.le
  refine h.join g (P.lower s).measurable (P.upper s).measurable (P.separate s)
    p.area (by unfold tolerance baseError; positivity) ?_
  intro i j
  rw [(P.halve s).1,(P.halve s).2]
  exact weighted_midpoint p.area (midpoint_error _ _ _ _)

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
