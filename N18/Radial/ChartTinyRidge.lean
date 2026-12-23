import N18.Radial.ChartTinyShared

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole Real

def Range (T : Tilt) (a : ℝ) := a ∈ Icc (0:ℝ) (7/1000) ∧
  T.s ≤ a ∧ 1-a/200 ≤ T.t

namespace Range
variable {T : Tilt} {a : ℝ} (h : Range T a)
include h

theorem almost : 1-a/20000 ≤ T.k := by
  have he : T.c*T.s ≤ 7/100*a :=
    mul_le_mul T.bias.2 h.2.1 (sqrt_nonneg _) (by norm_num)
  have h₀ := mul_nonneg T.bias.1 (show 0 ≤ T.s from sqrt_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_left h.1.2 h.1.1
  have h₂ := pow_le_pow_left₀ h₀ he 2
  nlinarith only [T.k_sq,h₂,h₁,h.1.1,h.1.2,T.k_pos]

theorem high : 999999/1000000 ≤ T.k := by linarith only [h.almost,h.1.2]

theorem upright : 999965/1000000 ≤ T.t := by linarith only [h.2.2,h.1.2]

theorem axis : T.rot.w ∈ Icc (0:ℝ) (1001/1000*a) := by
  have hs : 0 ≤ T.s := sqrt_nonneg _
  have hc : √(1-T.c^2) ≤ 1 := sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))
  refine ⟨div_nonneg (mul_nonneg (sqrt_nonneg _) hs) T.k_pos.le,
    (div_le_iff₀ T.k_pos).mpr ?_⟩
  have hu : T.u ≤ a := (mul_le_of_le_one_left hs hc).trans h.2.1
  linarith only [hu,h.1.1,mul_le_mul_of_nonneg_left h.high h.1.1]

theorem norm (R : Frame) : |(rect T.rot R).1 - T.xi R| ≤ a/20000 := by
  rw [Tilt.xi,← one_sub_mul]
  have low := sub_nonneg.mpr T.k_le
  rw [abs_of_nonneg (mul_nonneg low (rect_range T.rot R).1.1)]
  refine (mul_le_of_le_one_right low (rect_range T.rot R).1.2).trans ?_
  linarith only [h.almost]

theorem center (R : Frame) :
    |T.rot.h * (rect T.rot R).1 - T.xi R| ≤ 51/10000*a := by
  have ht : T.rot.h ≤ 1 := by nlinarith only [T.rot.norm,sq_nonneg T.rot.w]
  have hl : T.t ≤ T.rot.h := by
    change T.t ≤ T.t/T.k
    exact (le_div_iff₀ T.k_pos).mpr (mul_le_of_le_one_right T.tilt.1 T.k_le)
  have hu := (rect_range T.rot R).1
  have hl' := sub_nonneg.mpr ht
  have hj := mul_le_of_le_one_right hl' hu.2
  rw [sub_mul,one_mul] at hj
  have hv := mul_le_of_le_one_left hu.1 ht
  exact abs_le.mpr (by constructor <;> linarith only [h.2.2,h.1.1,hl,hj,hv,
    (abs_le.mp (h.norm R)).1,(abs_le.mp (h.norm R)).2])

theorem drift (R : Frame) :
    |Hats.height R - T.e R * T.t * T.xi R| ≤ 51/50*a := by
  have hz := rect_height T.rot R
  have he := Cap.unit_abs (T.e_sq R)
  have hj := abs_le.mp (h.center R)
  have h₀ := mul_le_of_le_one_right (sub_nonneg.mpr T.tilt.2) ((T.xi_range R).2.trans T.k_le)
  have h₁ := mul_le_of_le_one_left (T.xi_range R).1 T.tilt.2
  rw [hz,← show T.e R = foldSign T.rot R from rfl,mul_assoc (T.e R),← mul_sub,abs_mul,he,one_mul,
    zCoord,add_sub_right_comm]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_nonneg h.axis.1]
  have hs := mul_le_of_le_one_right h.axis.1 (Wing.Near.cosine (T := T) R)
  have ha : |T.rot.h*(rect T.rot R).1-T.t*T.xi R| ≤ 11/1000*a :=
    abs_le.mpr (by constructor <;> linarith only [hj.1,hj.2,h₀,h₁,h.2.2,h.1.1])
  linarith only [ha,h.axis.2,hs,h.1.1]

theorem height (R : Frame) : |Hats.height R - T.xi R| ≤ 103/100*a := by
  have e := Cap.unit_abs (T.e_sq R)
  have f := (abs_abs_sub_abs_le_abs_sub _ _).trans (h.drift R)
  rw [abs_of_nonneg (show 0 ≤ Hats.height R from abs_nonneg _),
    abs_mul,abs_mul,e,one_mul,abs_of_nonneg T.tilt.1,
    abs_of_nonneg (T.xi_range R).1] at f
  have j := mul_le_of_le_one_right (sub_nonneg.mpr T.tilt.2) ((T.xi_range R).2.trans T.k_le)
  have a' := mul_le_of_le_one_left (T.xi_range R).1 T.tilt.2
  exact abs_le.mpr (by constructor <;> linarith only [(abs_le.mp f).1,(abs_le.mp f).2,
    h.2.2,h.1.1,j,a'])

end Range

end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
