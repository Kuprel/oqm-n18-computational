import N18.Radial.ChartLatitudeTransit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open Curvature

/-- Cosine and sine of the angular move, expressed directly in the axes. -/
def cosine (D E : Rotation) := E.h * D.h + E.w * D.w
def sine (D E : Rotation) := E.h * D.w - E.w * D.h

theorem norm_step (D E : Rotation) : cosine D E ^ 2 + sine D E ^ 2 = 1 := by
  unfold cosine sine
  linear_combination (E.h^2 + E.w^2) * D.norm + E.norm

theorem loss_nn (D E : Rotation) : 0 ≤ 1 - cosine D E := by
  nlinarith only [norm_step D E,sq_nonneg (sine D E),sq_nonneg (1 - cosine D E)]

theorem projected (D E : Rotation) (h : D.ε = E.ε) (R : Frame) :
    E.along R = cosine D E * D.along R + sine D E * D.slope R := by
  rw [Rotation.along,Rotation.along,Rotation.slope,h,cosine,sine]
  linear_combination -(E.h * zed R + E.ε * E.w * east R) * D.norm

theorem ray_step (D E : Rotation) (h : D.ε = E.ε) (R : Frame) :
    ray E R = cosine D E * ray D R +
      sine D E * (foldSign D R * side (rect D R).1 (rect D R).2) := by
  rw [ray,ray,projected D E h,rect_side,foldSign]
  linear_combination -sine D E * orient (zed R) * D.slope R * orient_sq (D.along R)

theorem ray_range (D : Rotation) (R : Frame) : |ray D R| = (rect D R).1 := by
  rw [ray,abs_mul,show |orient (zed R)| = 1 by unfold orient;split <;>norm_num,one_mul]
  rfl

theorem side_unit (D : Rotation) (R : Frame) : |side (rect D R).1 (rect D R).2| ≤ 1 := by
  rw [rect_side,abs_mul,show |orient (D.along R)| = 1 by unfold orient;split <;>norm_num,one_mul]
  nlinarith only [rect_sphere D R,sq_abs (D.slope R),sq_nonneg (D.along R),
    sq_nonneg (north R),sq_nonneg (|D.slope R|-1)]

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
