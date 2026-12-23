import N18.Radial.ChartTinyFocusCut

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Focus

namespace Leg
variable (L : Leg) {T : Tilt} {x : Table}

def proj (T : Tilt) (R : Frame) := (rect (T.starRotation L.choice) R).1

theorem proj_eq (T : Tilt) (R : Frame) :
    L.proj T R = (L.ring.C.root:ℝ) + sign L.ring.pos * L.y T R := by
  rw [y,← mul_assoc,← sq,sign_sq,one_mul]
  unfold proj; ring

theorem xi_eq (T : Tilt) (R : Frame) :
    T.xi R = (L.ring.C.root:ℝ) + sign L.ring.pos * L.ring.y T R := by
  rw [Ring.y,← mul_assoc,← sq,sign_sq,one_mul]
  ring

theorem height (hL : L ∈ all) (h : x ∈ L.live T) :
    Hats.height x.1.1 = sign L.e *
      zCoord (T.starRotation L.choice) (L.proj T x.1.1) (L.angle T x.1.1) := by
  rw [rect_height (T.starRotation L.choice),L.folded hL h]
  rfl

theorem capX (hL : L ∈ all) (h : x ∈ L.live T) :
    (capAxis x.1.1).x = sign L.e *
      xCoord (T.starRotation L.choice) (L.proj T x.1.1) (L.angle T x.1.1) := by
  rw [rect_cap (T.starRotation L.choice),L.folded hL h]
  rfl

theorem longitude (hL : L ∈ all) (h : x ∈ L.live T) :
    Phase.x x.1.1 = (capAxis x.1.1).x / Real.sqrt (1 - Hats.height x.1.1 ^ 2) := by
  rw [rect_cos (T.starRotation L.choice),L.folded hL h,L.capX hL h,L.height hL h,
    mul_pow,sign_sq,one_mul]
  rfl

theorem shift_eq (h : x ∈ L.live T) :
    L.shift T x.1.1 = sign L.ring.b * L.ring.C.polarity * T.c *
      (Hats.height x.1.1 - sign L.e * T.t * L.ring.C.root) := by
  rw [shift,Tilt.offset,Tilt.shift,h.2.2.1]
  ring

theorem start (hL : L ∈ all) (h : x ∈ L.live T) {b : ℝ}
    (hb : T.den L.choice*b ≤ L.shift T x.1.1) :
    b ≤ L.y T x.1.1 := by
  refine le_of_mul_le_mul_left ?_ (T.den_pos L.choice)
  rw [← L.lead hL h]
  exact hb.trans (le_add_of_nonneg_left h.2.1.1)

theorem finish (hL : L ∈ all) (h : x ∈ L.live T) {b : ℝ}
    (hb : (L.ring.span:ℝ) + L.shift T x.1.1 ≤ T.den L.choice*b) :
    L.y T x.1.1 ≤ b := by
  refine le_of_mul_le_mul_left ?_ (T.den_pos L.choice)
  rw [← L.lead hL h]
  exact (add_le_add_left h.2.1.2 _).trans hb

end Leg

end Focus

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
