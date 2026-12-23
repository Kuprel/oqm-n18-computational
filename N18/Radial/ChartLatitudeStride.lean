import N18.Radial.ChartLatitudeArcStep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

structure Stride (D E : Rotation) (a b : ℝ) : Prop where
  aligned : D.ε = E.ε
  tail : 1-cosine D E ≤ a
  span : sine D E ∈ Icc 0 b
  short : a+b < 1/4

namespace Stride
variable {D E : Rotation} {a b : ℝ} (h : Stride D E a b)
  {C : Circle} {g : Bool} {R : Frame} {e : ℝ}

include h

theorem tail_nn : 0 ≤ a := (loss_nn _ _).trans h.tail
theorem span_nn : 0 ≤ b := h.span.1.trans h.span.2

theorem change_le (hr : flux C g e E R ≤ 0) :
    flux C g e D R ≤ a + b * max 0
      (-(sign g * C.polarity * foldSign D R) * side (rect D R).1 (rect D R).2) := by
  let d := sign g * C.polarity
  have hd : d^2 = 1 := by simp only [d,mul_pow,sign_sq,Circle.polarity_sq,one_mul]
  have hw : d * ray D R ≤ 1 := by
    apply (le_abs_self _).trans
    rw [abs_mul,ray_range,← Real.sqrt_sq_eq_abs d,hd,Real.sqrt_one,one_mul]
    exact (rect_range D R).1.2
  let y := -(d * foldSign D R) * side (rect D R).1 (rect D R).2
  have hm : sine D E * y ≤ b * max 0 y :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) h.span.1).trans
      (mul_le_mul_of_nonneg_right h.span.2 (le_max_left _ _))
  have hc : (1 - cosine D E) * (d * ray D R) ≤ a :=
    (mul_le_of_le_one_right (loss_nn _ _) hw).trans h.tail
  calc
    _ = flux C g e E R + (1-cosine D E) * (d * ray D R) + sine D E * y := by
      rw [flux,flux,ray_step D E h.aligned]
      unfold y d
      ring
    _ ≤ _ := add_le_add ((add_le_of_nonpos_left hr).trans hc) hm

theorem coarse (hr : flux C g e E R ≤ 0) : flux C g e D R ≤ a + b := by
  refine (h.change_le hr).trans (add_le_add le_rfl (mul_le_of_le_one_right h.span_nn ?_))
  refine max_le zero_le_one ((le_abs_self _).trans ?_)
  rw [abs_mul,abs_neg,← Real.sqrt_sq_eq_abs (sign g * C.polarity * foldSign D R),
    mul_pow,mul_pow,sign_sq,Circle.polarity_sq,fold_sq]
  simpa using side_unit D R

end Stride

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
