import N18.Radial.ChartMidJoint

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace Limit

def addOn (n m u t : ℤ) :=
  Fixed.up (100000*n + u*m + t*priceUnit) unit

theorem addOn_bound (n m u t : ℤ) :
    Strip.jitter*price n + real u * price m + real t ≤ price (addOn n m u t) := by
  have h := Fixed.le_up (100000*n + u*m + t*priceUnit) unit_pos
  change _ ≤ (addOn n m u t:ℝ)*unit at h
  push_cast at h
  have p := price_pos
  have s := unit_cast
  unfold Strip.jitter real price
  rw [Int.cast_ofNat]
  field_simp
  linarith only [h]

def threshold (A : Affine) (J : Joint) (E : Edges) (X : Summary) (flip : Bool) :=
  J.limit A flip +
    addOn (total A) (trend A) (Edges.drift E.c E.d) (if flip then X.high else -X.low)

theorem ceiling {P : Pane} {E : Edges} (p : P.Good) (h : E.Matches P 13)
    (A : Affine) (J : Joint) (X : Summary) (flip : Bool) :
    P.top (price (J.limit A flip) + Strip.jitter*price (total A)) (price (trend A))
      (real X.low) (real X.high) flip ≤ price (threshold A J E X flip) := by
  have q := mul_le_mul_of_nonneg_right (Edges.drift_ok h.2.2.1 h.2.2.2 p.run.le)
    (nonnegative A)
  have t := addOn_bound (total A) (trend A) (Edges.drift E.c E.d)
    (if flip then X.high else -X.low)
  rw [Pane.top,threshold,price_add]
  cases flip <;> simp only [if_true,Bool.false_eq_true,if_false,real_neg] at t ⊢ <;>
    linarith only [q,t]

end Limit

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
