import N18.Radial.ChartTinyStarRotation
import N18.Radial.ChartTinyRamps

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Curvature Real Mesh


namespace Tilt
variable (T : Tilt)

variable (C : Circle) (R : Frame) (b a : Bool)

def starDir := sign b * C.polarity * T.eps R a

theorem starDir_sq : T.starDir C R b a ^ 2 = 1 := by
  simp only [starDir,mul_pow,sign_sq,C.polarity_sq,T.eps_sq,one_mul]

theorem starDir_cases : T.starDir C R b a = 1 ∨ T.starDir C R b a = -1 :=
  sq_eq_one_iff.mp (T.starDir_sq C R b a)

theorem star_lead :
    T.branch C R b a + T.offset C R b =
      T.den a * (T.starDir C R b a * (T.star R a - C.root)) := by
  have e := T.lead_eq C R a
  unfold lead at e
  unfold branch offset starDir
  linear_combination sign b * C.polarity * e

theorem star_pos_of_lead (hc : C.root = 0) (hd : T.starDir C R b a = 1)
    (h : 0 < T.branch C R b a + T.offset C R b) :
    0 < T.star R a := by
  rw [T.star_lead,hd,one_mul,hc,Rat.cast_zero,sub_zero] at h
  exact pos_of_mul_pos_right h (T.den_pos a).le

theorem star_pos_of_xi (h : T.c < T.xi R) : 0 < T.star R a := by
  refine div_pos ?_ (T.den_pos a)
  have hh : |Hats.height R| ≤ 1 := by
    rw [Hats.height,abs_abs]
    nlinarith only [sq_sample R,sq_abs (zed R),sq_nonneg (east R),
      sq_nonneg (north R),sq_nonneg (|zed R|-1)]
  have hp : |T.eps R a*T.c*Hats.height R| ≤ T.c := by
    rw [abs_mul,abs_mul,abs_of_nonneg T.bias.1,← Real.sqrt_sq_eq_abs (T.eps R a),
      T.eps_sq,Real.sqrt_one,one_mul]
    exact mul_le_of_le_one_right T.bias.1 hh
  linarith only [h,(abs_le.mp hp).1]

/-- The original chart radius is affine in the signed distance to the
response root in the rotated coordinates, with a height correction. -/
theorem star_avail (h : 0 ≤ T.star R a) :
    T.branch C R b a =
      T.den a * (T.starDir C R b a * ((rect (T.starRotation a) R).1 - C.root)) -
      T.offset C R b := by
  rw [T.star_rect,abs_of_nonneg h]
  exact eq_sub_of_add_eq (T.star_lead C R b a)

theorem star_radius (h : 0 ≤ T.star R a) (hd : T.branch C R b a = T.radius C R) :
    T.radius C R =
      T.den a * (T.starDir C R b a * ((rect (T.starRotation a) R).1 - C.root)) -
      sign b * C.polarity * T.c * (Hats.height R - T.e R * T.t * C.root) := by
  rw [← hd,T.star_avail C R b a h,offset,shift]
  ring

end Tilt

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
