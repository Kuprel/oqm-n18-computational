import N18.Radial.ChartTinyCentre

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Wing
open Pole


open Cap (elevation elevation_nn mark_one whole)

def debitRate (i : Axis) := 3/4 * elevation i

theorem debit_other (i : Axis) (hi : partner i) : debitRate i = 0 := by
  rw [debitRate,elevation,if_neg (not_lt.mpr hi),mul_zero]

theorem debit_north (R : Frame) : bill mark debitRate (northTag R) ≤ 3/4 * Hats.height R := by
  apply primary_rate
  intro i _
  have e (s : Slot) : debitRate (toKey i,s) = 3/4 * (level i:ℝ) := by
    simp [debitRate,elevation,toKey,level,i.isLt]
  rw [tone]
  simp only [e,← Finset.sum_mul,slot_one]
  exact le_of_eq (by ring)


def factor (s : Bool) : ℝ := if s then 80 else 1
theorem factor_nn (s : Bool) : 0 ≤ factor s := by cases s <;> norm_num [factor]

def bound (K : Rates) := ∀ i j, partner j →
  K i j ≤ factor (catalogue j.1).straight * elevation i

theorem direct {K : Rates} (h : bound K) (i : Axis)
    {s b : Bool} (ho : (s,b) ≠ (true,true)) {R : Frame} (hR : Interior R) :
    bill mark (K i) (tag s b R) ≤ factor s * elevation i := by
  calc
    _ ≤ ∑ j : Axis, mark j (tag s b R) * (factor s * elevation i) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : partner j
      · by_cases g : s = (catalogue j.1).straight
        · exact mul_le_mul_of_nonneg_left (by rw [g]; exact h i j hj) (mark_nn _ _)
        have hz : mark j (tag s b R) = 0 := by
          have e : (s,b) ≠ ((catalogue j.1).straight,(catalogue j.1).positive) :=
            fun e => g (Prod.mk.inj e).1
          simp [mark,feature,columnValue,tag,e]
        rw [hz,zero_mul,zero_mul]
      rw [mark_none hj (show ¬primary (tag s b R) from ho),zero_mul,zero_mul]
    _ = _ := by rw [← Finset.sum_mul,mark_one s b hR,one_mul]

def fee (B : Ring) := if (B.C.straight,B.b) = (true,true) then 0 else factor B.C.straight/120

def shift (T : Tilt) (B : Ring) :=
  if (B.C.straight,B.b) = (true,true) then 0 else T.c/121
def free (T : Tilt) (B : Ring) :=
  if (B.C.straight,B.b) = (true,true) then (∅ : Set Table)
  else (whole B).area T 0 (T.c/121)

theorem shift_nn (T : Tilt) (B : Ring) : 0 ≤ shift T B := by
  unfold shift
  split
  · exact le_rfl
  exact div_nonneg T.bias.1 (by norm_num)

theorem direct_major {K : Rates} (h : bound K) {T : Tilt} (hnr : Near T) (B : Ring) (i : Axis) :
    Major {x | x ∈ free T B ∧ Interior x.1.1}
      (bill mark (K i)) (T.c * elevation i * fee B) := by
  have hn := elevation_nn i
  have hc := T.bias.1
  have hf := factor_nn B.C.straight
  unfold free fee
  split
  · simp only [mem_empty_iff_false,false_and,ofPred_false,mul_zero]
    exact Major.empty.widen (by positivity)
  next he =>
    refine Major.widen (Major.strip B.C.straight B.b ((whole B).strip T)
      (show (0:ℝ) ≤ T.c/121 by positivity) (mul_nonneg hf hn) ?_) ?_
    · rintro x ⟨hx,hR⟩
      have e := (whole B).tag_eq T hx
      exact ⟨x.1.1,hx.2,e,by rw [e]; exact direct h i he hR⟩
    change factor B.C.straight * elevation i * ((1-0)/T.k * (T.c/121-0)) ≤ _
    rw [sub_zero,sub_zero,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ T.k_pos]
    have hz := mul_nonneg (mul_nonneg hc hn) hf
    linarith only [mul_le_mul_of_nonneg_left hnr.almost hz,hz]



end Wing


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
