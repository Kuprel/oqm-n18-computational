import N18.Radial.ChartLatitudeFluxCombine

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

/-- A parameter rectangle in tilt and bias. -/
structure PatchBox where
  lo : ℚ
  hi : ℚ
  small : ℚ
  large : ℚ

def PatchBox.contains (P : PatchBox) (T : Tilt) :=
  T.t ∈ Icc (P.lo:ℝ) P.hi ∧ T.c ∈ Icc (P.small:ℝ) P.large

theorem linear_nonneg {l u y : ℝ} (h : y ∈ Icc l u) (a b : ℝ)
    (hl : 0 ≤ a+l*b) (hu : 0 ≤ a+u*b) : 0 ≤ a+y*b := by
  rcases le_total 0 b with g|g
  · exact hl.trans (add_le_add_right (mul_le_mul_of_nonneg_right h.1 g) _)
  · exact hu.trans (add_le_add_right (mul_le_mul_of_nonpos_right h.2 g) _)

def net (x r d t c : ℚ) := d*(t-x+c*(r-x*r*t))

def PatchBox.check (P : PatchBox) (x r d : ℚ) :=
  decide (0 ≤ net x r d P.lo P.small ∧ 0 ≤ net x r d P.hi P.small ∧
    0 ≤ net x r d P.lo P.large ∧ 0 ≤ net x r d P.hi P.large)

theorem PatchBox.compare {P : PatchBox} {T : Tilt} {x r d : ℚ}
    (h : P.contains T) (e : P.check x r d = true) :
    0 ≤ (d:ℝ)*(T.t-x+T.c*(r-(x:ℝ)*r*T.t)) := by
  have H := of_decide_eq_true e
  unfold net at H
  have m : 0 ≤ (d:ℝ)*T.t-d*x+T.c*((d:ℝ)*r-d*x*r*T.t) := by
    refine linear_nonneg h.2 _ _ ?_ ?_
    · convert linear_nonneg h.1 ((d:ℝ)*r*P.small-d*x) (d-(d:ℝ)*x*r*P.small) ?_ ?_ using 1
      · ring
      · exact_mod_cast (by linarith only [H.1] :
          0 ≤ (d*r*P.small-d*x)+P.lo*(d-d*x*r*P.small))
      · exact_mod_cast (by linarith only [H.2.1] :
          0 ≤ (d*r*P.small-d*x)+P.hi*(d-d*x*r*P.small))
    · convert linear_nonneg h.1 ((d:ℝ)*r*P.large-d*x) (d-(d:ℝ)*x*r*P.large) ?_ ?_ using 1
      · ring
      · exact_mod_cast (by linarith only [H.2.2.1] :
          0 ≤ (d*r*P.large-d*x)+P.lo*(d-d*x*r*P.large))
      · exact_mod_cast (by linarith only [H.2.2.2] :
          0 ≤ (d*r*P.large-d*x)+P.hi*(d-d*x*r*P.large))
  linarith only [m]

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
