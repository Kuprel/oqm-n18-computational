import N18.Radial.ChartTinyTilt

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Curvature Real Mesh


namespace Tilt
variable (T : Tilt)

/-- For each conditional direction the moving root is the ordinary
absolute projection onto this rotated axis. -/
def starRotation (a : Bool) : Rotation where
  h := (T.t + sign a*T.c)/T.den a
  w := T.u/T.den a
  ε := 1
  norm := by
    rw [div_pow,div_pow,← add_div,div_eq_iff (pow_pos (T.den_pos a) 2).ne',one_mul,den]
    linear_combination T.k_norm + T.k_sq - T.c^2*T.s_sq + T.c^2*(1-T.t^2)*sign_sq a
  unit := one_pow _

theorem star_along (R : Frame) (a : Bool) :
    (T.starRotation a).along R = (T.k*T.rot.along R + sign a*T.c*zed R)/T.den a := by
  change (T.t + sign a*T.c)/T.den a * zed R + 1*(T.u/T.den a)*east R =
    (T.k * (T.t/T.k * zed R + 1*(T.u/T.k)*east R) + sign a*T.c*zed R)/T.den a
  have hk := T.k_pos.ne'
  have hd := (T.den_pos a).ne'
  field_simp
  ring

theorem star_signed (R : Frame) (a : Bool) :
    orient (T.rot.along R) * (T.starRotation a).along R = T.star R a := by
  rw [T.star_along,← mul_div_assoc,star,xi,eps,e,foldSign,Hats.height]
  change _ = (T.k*|T.rot.along R| +
    sign a*(orient (T.rot.along R)*orient (zed R))*T.c*|zed R|)/T.den a
  rw [← orient_mul (T.rot.along R),← orient_mul (zed R)]
  congr 1
  linear_combination -sign a * orient (T.rot.along R) * T.c * zed R * orient_sq (zed R)

theorem star_rect (R : Frame) (a : Bool) :
    (rect (T.starRotation a) R).1 = |T.star R a| := by
  rw [← T.star_signed,abs_mul]
  have h : |orient (T.rot.along R)| = 1 := by unfold orient; split <;> norm_num
  rw [h,one_mul]; rfl

theorem star_folded (R : Frame) (a : Bool) :
    foldSign (T.starRotation a) R * (rect (T.starRotation a) R).1 = T.e R * T.star R a := by
  rw [← T.star_signed,e,foldSign,foldSign]
  change orient ((T.starRotation a).along R) * orient (zed R) * |(T.starRotation a).along R| = _
  rw [← orient_mul ((T.starRotation a).along R)]
  linear_combination orient (zed R) * (T.starRotation a).along R *
    (orient_sq ((T.starRotation a).along R) - orient_sq (T.rot.along R))

theorem star_fold_pos {R : Frame} {a : Bool} (h : 0 < T.star R a) :
    foldSign (T.starRotation a) R = T.e R := by
  have e := T.star_folded R a
  rw [T.star_rect,abs_of_pos h] at e
  exact mul_right_cancel₀ h.ne' e

theorem star_fold_neg {R : Frame} {a : Bool} (h : T.star R a < 0) :
    foldSign (T.starRotation a) R = -T.e R := by
  have e := T.star_folded R a
  rw [T.star_rect,abs_of_neg h,mul_neg] at e
  apply mul_right_cancel₀ h.ne
  rw [neg_mul]
  exact neg_eq_iff_eq_neg.mp e

theorem coord_folded {R : Frame} (hR : Interior R) (a : Bool) :
    Chart.coord T.c T.t a (latitude R) (longitude R) =
      sign a * foldSign (T.starRotation a) R * (rect (T.starRotation a) R).1 := by
  rw [T.coord_eq hR,mul_assoc (sign a),T.star_folded,eps,mul_assoc]

theorem coord_abs {R : Frame} (hR : Interior R) (a : Bool) :
    |Chart.coord T.c T.t a (latitude R) (longitude R)| = (rect (T.starRotation a) R).1 := by
  rw [T.coord_eq hR,T.star_rect,abs_mul,show |T.eps R a| = 1 by
    rw [← Real.sqrt_sq_eq_abs (T.eps R a),T.eps_sq,Real.sqrt_one],one_mul]

end Tilt

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
