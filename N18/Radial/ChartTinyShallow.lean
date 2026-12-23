import N18.Radial.ChartTinySliverPaid

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole Real

def Near (T : Tilt) := 999967/1000000 ≤ T.t ∧ T.c ≤ 1/500000

namespace Near
variable {T : Tilt} (h : Near T)
include h

theorem small : T.s ≤ 813/100000 := by
  have ht := h.1
  nlinarith only [ht,T.tilt.1,T.s_sq,sq_nonneg (T.s-813/100000)]

theorem almost : 99999999/100000000 ≤ T.k := by
  have g : T.c*T.s ≤ 1/500000 * (813/100000) :=
    mul_le_mul h.2 h.small (sqrt_nonneg _) (by norm_num)
  have h₀ := mul_nonneg T.bias.1 (show 0 ≤ T.s from sqrt_nonneg _)
  nlinarith only [T.k_sq,h₀,g,T.k_pos]

theorem axis : T.rot.w ∈ Icc (0:ℝ) (814/100000) := by
  have hs : 0 ≤ T.s := sqrt_nonneg _
  have hc : √(1-T.c^2) ≤ 1 := sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  refine ⟨div_nonneg (mul_nonneg (sqrt_nonneg _) hs) T.k_pos.le,
    (div_le_iff₀ T.k_pos).mpr ?_⟩
  have hu : T.u ≤ 813/100000 := (mul_le_of_le_one_left hs hc).trans h.small
  linarith only [hu,h.almost]

theorem norm (R : Frame) : |(rect T.rot R).1 - T.xi R| ≤ 1/100000000 := by
  rw [Tilt.xi,← one_sub_mul]
  have low := sub_nonneg.mpr T.k_le
  rw [abs_of_nonneg (mul_nonneg low (rect_range T.rot R).1.1)]
  refine (mul_le_of_le_one_right low (rect_range T.rot R).1.2).trans ?_
  linarith only [h.almost]

omit h in
theorem cosine (R : Frame) : |side (rect T.rot R).1 (rect T.rot R).2| ≤ 1 := by
  rw [rect_side,abs_mul]
  have ho : |orient (T.rot.along R)| = 1 := by unfold orient; split <;> norm_num
  rw [ho,one_mul]
  exact abs_le.mpr (by constructor <;>
    nlinarith only [rect_sphere T.rot R,sq_nonneg (T.rot.along R),sq_nonneg (north R)])

theorem drift (R : Frame) :
    |Hats.height R - T.e R * T.t * T.xi R| ≤ 818/100000 := by
  have hz := rect_height T.rot R
  have he : |T.e R| = 1 := by rcases sq_eq_one_iff.mp (T.e_sq R) with e|e <;> simp [e]
  have ht : T.rot.h ≤ 1 := by nlinarith only [T.rot.norm,sq_nonneg T.rot.w]
  have hl : T.t ≤ T.rot.h := by
    change T.t ≤ T.t/T.k
    exact (le_div_iff₀ T.k_pos).mpr (mul_le_of_le_one_right T.tilt.1 T.k_le)
  have hu := (rect_range T.rot R).1
  have hj : |T.rot.h * (rect T.rot R).1 - T.t*T.xi R| ≤ 34/1000000 := by
    rw [show T.rot.h * (rect T.rot R).1 - T.t*T.xi R =
      (T.rot.h-T.t)*(rect T.rot R).1 + T.t*((rect T.rot R).1-T.xi R) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hl),abs_of_nonneg T.tilt.1,
      abs_of_nonneg hu.1]
    have ha : 999967/1000000 ≤ T.t := h.1
    linarith only [ha,ht,mul_le_of_le_one_right (sub_nonneg.mpr hl) hu.2,
      mul_le_of_le_one_left (abs_nonneg ((rect T.rot R).1-T.xi R)) T.tilt.2,h.norm R]
  rw [hz,← show T.e R = foldSign T.rot R from rfl,mul_assoc (T.e R),← mul_sub,abs_mul,he,one_mul,
    zCoord,add_sub_right_comm]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg h.axis.1]
  linarith only [hj,h.axis.2,mul_le_of_le_one_right h.axis.1 (cosine (T := T) R)]

theorem height (R : Frame) : |Hats.height R - T.xi R| ≤ 822/100000 := by
  have e : |T.e R| = 1 := by rcases sq_eq_one_iff.mp (T.e_sq R) with e|e <;> simp [e]
  have f := (abs_abs_sub_abs_le_abs_sub _ _).trans (h.drift R)
  rw [abs_of_nonneg (show 0 ≤ Hats.height R from abs_nonneg _),
    abs_mul,abs_mul,e,one_mul,abs_of_nonneg T.tilt.1,
    abs_of_nonneg (T.xi_range R).1] at f
  have ht : 999967/1000000 ≤ T.t := h.1
  have j := mul_le_of_le_one_right (sub_nonneg.mpr T.tilt.2) ((T.xi_range R).2.trans T.k_le)
  have a := mul_le_of_le_one_left (T.xi_range R).1 T.tilt.2
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp f).1,(abs_le.mp f).2,ht,j,a])

end Near

end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
