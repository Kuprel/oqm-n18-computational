import N18.Radial.ChartTinyShallow

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole Real

open Cap (unit_abs)

namespace Near
variable {T : Tilt} (h : Near T)
include h

theorem star (R : Frame) (a : Bool) : |T.star R a - T.xi R| ≤ 1/50000000 := by
  have e : T.star R a - T.xi R =
      T.eps R a * T.c * (Hats.height R - T.e R * T.t * T.xi R) / T.den a := by
    rw [Tilt.star,div_sub' (T.den_pos a).ne']
    congr 1
    rw [Tilt.den]
    linear_combination T.c*T.t*T.xi R * T.eps_den R a
  rw [e,abs_div,abs_mul,abs_mul,unit_abs (T.eps_sq R a),one_mul,
    abs_of_nonneg T.bias.1,abs_of_pos (T.den_pos a),div_le_iff₀ (T.den_pos a)]
  linarith only [mul_le_mul h.2 (h.drift R) (abs_nonneg _) (by norm_num),T.den_low a]

theorem axis_rate (a : Bool) : |axial T.c T.t a - sign a| ≤ 1/20000 := by
  have e : axial T.c T.t a - sign a = ((T.c-sign a)*(1-T.t))/T.den a := by
    change (T.c+sign a*T.t)/T.den a - sign a = _
    rw [div_sub' (T.den_pos a).ne']
    congr 1
    rw [Tilt.den]
    linear_combination -T.c*T.t*sign_sq a
  have ht : 999967/1000000 ≤ T.t := h.1
  have hu : |T.c-sign a| ≤ 107/100 := by
    refine (abs_sub _ _).trans ?_
    rw [unit_abs (sign_sq a),abs_of_nonneg T.bias.1]
    linarith only [T.bias.2]
  rw [e,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr T.tilt.2),
    abs_of_pos (T.den_pos a),div_le_iff₀ (T.den_pos a)]
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr T.tilt.2),ht,T.den_low a]

theorem offset (R : Frame) (C : Circle) (b : Bool) :
    -T.c * (T.radius C R + 818/100000) ≤ T.offset C R b := by
  have f : |Hats.height R - T.e R*T.t*C.root| ≤ T.radius C R + 818/100000 := by
    rw [show Hats.height R - T.e R*T.t*C.root =
      T.e R*T.t*(T.xi R-C.root) + (Hats.height R-T.e R*T.t*T.xi R) by ring]
    refine (abs_add_le ..).trans (add_le_add ?_ (h.drift R))
    rw [abs_mul,abs_mul,unit_abs (T.e_sq R),one_mul,abs_of_nonneg T.tilt.1]
    exact mul_le_of_le_one_left (abs_nonneg _) T.tilt.2
  have u := mul_le_mul_of_nonneg_left f T.bias.1
  rw [neg_mul]
  apply (abs_le.mp ?_).1
  rw [Tilt.offset,Tilt.shift,abs_mul,abs_mul,abs_mul,unit_abs (sign_sq _),
    unit_abs C.polarity_sq,one_mul,one_mul,abs_of_nonneg T.bias.1]
  exact u


theorem center (R : Frame) :
    |T.rot.h * (rect T.rot R).1 - T.xi R| ≤ 34/1000000 := by
  have ht : T.rot.h ≤ 1 := by nlinarith only [T.rot.norm,sq_nonneg T.rot.w]
  have hl : T.t ≤ T.rot.h := by
    change T.t ≤ T.t/T.k
    exact (le_div_iff₀ T.k_pos).mpr (mul_le_of_le_one_right T.tilt.1 T.k_le)
  have hu := (rect_range T.rot R).1
  have hl' := sub_nonneg.mpr ht
  have hj := mul_le_of_le_one_right hl' hu.2
  rw [sub_mul,one_mul] at hj
  have hv := mul_le_of_le_one_left hu.1 ht
  exact abs_le.mpr (by constructor <;> linarith only [h.1,hl,hj,hv,
    (abs_le.mp (h.norm R)).1,(abs_le.mp (h.norm R)).2])

end Near

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
