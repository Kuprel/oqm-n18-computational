import N18.Radial.ChartTinyRidge

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Ridge
open Pole Real

open Cap (unit_abs)

namespace Range
variable {T : Tilt} {r : ℝ} (h : Range T r)
include h

theorem star (R : Frame) (a : Bool) : |T.star R a - T.xi R| ≤ 77/1000*r := by
  have e : T.star R a - T.xi R =
      T.eps R a * T.c * (Hats.height R - T.e R * T.t * T.xi R) / T.den a := by
    rw [Tilt.star,div_sub' (T.den_pos a).ne']
    congr 1
    rw [Tilt.den]
    linear_combination T.c*T.t*T.xi R * T.eps_den R a
  rw [e,abs_div,abs_mul,abs_mul,unit_abs (T.eps_sq R a),one_mul,
    abs_of_nonneg T.bias.1,abs_of_pos (T.den_pos a),div_le_iff₀ (T.den_pos a)]
  linarith only [mul_le_mul T.bias.2 (h.drift R) (abs_nonneg _) (by norm_num),
    mul_le_mul_of_nonneg_left (T.den_low a) h.1.1,h.1.1]

theorem axis_rate (a : Bool) : |axial T.c T.t a - sign a| ≤ 1/20000 := by
  have e : axial T.c T.t a - sign a = ((T.c-sign a)*(1-T.t))/T.den a := by
    change (T.c+sign a*T.t)/T.den a - sign a = _
    rw [div_sub' (T.den_pos a).ne']
    congr 1
    rw [Tilt.den]
    linear_combination -T.c*T.t*sign_sq a
  have ht := h.upright
  have hu : |T.c-sign a| ≤ 107/100 := by
    refine (abs_sub _ _).trans ?_
    rw [unit_abs (sign_sq a),abs_of_nonneg T.bias.1]
    linarith only [T.bias.2]
  rw [e,abs_div,abs_mul,abs_of_nonneg (sub_nonneg.mpr T.tilt.2),
    abs_of_pos (T.den_pos a),div_le_iff₀ (T.den_pos a)]
  linarith only [mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr T.tilt.2),ht,T.den_low a]

theorem offset (R : Frame) (C : Circle) (b : Bool) :
    -T.c * (T.radius C R + 51/50*r) ≤ T.offset C R b := by
  have f : |Hats.height R - T.e R*T.t*C.root| ≤ T.radius C R + 51/50*r := by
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


end Range
open Cap (elevation elevation_nn mark_one whole)

def debitRate (a : ℝ) (i : Axis) := 100*a * elevation i

theorem debit_other (a : ℝ) (i : Axis) (hi : partner i) : debitRate a i = 0 := by
  rw [debitRate,elevation,if_neg (not_lt.mpr hi),mul_zero]

theorem debit_north (a : ℝ) (R : Frame) : bill mark (debitRate a) (northTag R) ≤ 100*a * Hats.height R := by
  apply primary_rate
  intro i _
  have e (s : Slot) : debitRate a (toKey i,s) = 100*a * (level i:ℝ) := by
    simp [debitRate,elevation,toKey,level,i.isLt]
  rw [tone]
  simp only [e,← Finset.sum_mul,slot_one]
  exact le_of_eq (by ring)



open Wing (factor factor_nn bound direct)
def fee (B : Ring) := if (B.C.straight,B.b) = (true,true) then 0 else Wing.factor B.C.straight*10/9

def shift (a : ℝ) (T : Tilt) (B : Ring) :=
  if (B.C.straight,B.b) = (true,true) then 0 else (T.c*a*(11/10))
def free (a : ℝ) (T : Tilt) (B : Ring) :=
  if (B.C.straight,B.b) = (true,true) then (∅ : Set Table)
  else (whole B).area T 0 ((T.c*a*(11/10)))

theorem shift_nn {a : ℝ} (ha : 0 ≤ a) (T : Tilt) (B : Ring) : 0 ≤ shift a T B := by
  unfold shift
  split
  · exact le_rfl
  exact mul_nonneg (mul_nonneg T.bias.1 ha) (by norm_num)

theorem direct_major {a : ℝ} {K : Rates} (h : bound K) {T : Tilt} (hnr : Range T a) (B : Ring) (i : Axis) :
    Major {x | x ∈ free a T B ∧ Interior x.1.1}
      (bill mark (K i)) (T.c * a * elevation i * fee B) := by
  have hn := elevation_nn i
  have ha := hnr.1.1
  have hc := T.bias.1
  have hf := factor_nn B.C.straight
  unfold free fee
  split
  · simp only [mem_empty_iff_false,false_and,ofPred_false,mul_zero]
    exact Major.empty.widen (by positivity)
  next he =>
    refine Major.widen (Major.strip B.C.straight B.b ((whole B).strip T)
      (show (0:ℝ) ≤ (T.c*a*(11/10)) by positivity) (mul_nonneg hf hn) ?_) ?_
    · rintro x ⟨hx,hR⟩
      have e := (whole B).tag_eq T hx
      exact ⟨x.1.1,hx.2,e,by rw [e]; exact direct h i he hR⟩
    change Wing.factor B.C.straight * elevation i * ((1-0)/T.k * ((T.c*a*(11/10))-0)) ≤ _
    rw [sub_zero,sub_zero,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ T.k_pos]
    have hz := mul_nonneg (mul_nonneg (mul_nonneg hc ha) hn) hf
    linarith only [mul_le_mul_of_nonneg_left hnr.high hz,hz]




end Ridge


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
