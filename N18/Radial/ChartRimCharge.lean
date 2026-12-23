import N18.Radial.ChartTinySpending

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Rim
open Tiny Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers Cap

def debitRate (i : Axis) := elevation i / 32

theorem debit_other (i : Axis) (hi : partner i) : debitRate i = 0 := by
  rw [debitRate,elevation,if_neg (not_lt.mpr hi),zero_div]

theorem debit_north (R : Frame) : bill mark debitRate (northTag R) ≤ 1/32 * Hats.height R := by
  apply primary_rate
  intro i _
  have e (s : Slot) : debitRate (toKey i,s) = level i / (32:ℝ) := by
    simp [debitRate,elevation,toKey,level,i.isLt]
  rw [tone]
  simp only [e,← Finset.sum_mul,slot_one]
  exact le_of_eq (by ring)


def limit (s : Bool) : ℝ := if s then 60 else 1
def fee (B : Ring) : ℝ :=
  if (B.C.straight,B.b) = (true,true) then 0 else limit B.C.straight

theorem limit_nn (s : Bool) : 0 ≤ limit s := by
  unfold limit; split <;> norm_num

def bound (K : Rates) := ∀ i j, partner j → K i j ≤ limit (catalogue j.1).straight * elevation i

theorem direct {K : Rates} (h : bound K) (i : Axis)
    {s b : Bool} (ho : (s,b) ≠ (true,true)) {R : Frame} (hR : Interior R) :
    bill mark (K i) (tag s b R) ≤ limit s * elevation i := by
  calc
    _ ≤ ∑ j : Axis, mark j (tag s b R) * (limit s * elevation i) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : partner j
      · by_cases e : (catalogue j.1).straight = s
        · exact mul_le_mul_of_nonneg_left (by rw [← e]; exact h i j hj) (mark_nn _ _)
        have hz : mark j (tag s b R) = 0 := by
          simp [mark,feature,columnValue,tag,Ne.symm e]
        rw [hz,zero_mul,zero_mul]
      rw [mark_none hj (show ¬primary (tag s b R) from ho),zero_mul,zero_mul]
    _ = _ := by rw [← Finset.sum_mul,mark_one s b hR,one_mul]

def shift (T : Tilt) (B : Ring) :=
  if (B.C.straight,B.b) = (true,true) then 0 else T.c/2500
def free (T : Tilt) (B : Ring) :=
  if (B.C.straight,B.b) = (true,true) then (∅ : Set Table)
  else (whole B).area T 0 (T.c/2500)

theorem shift_nn (T : Tilt) (B : Ring) : 0 ≤ shift T B := by
  unfold shift
  split
  · exact le_rfl
  exact div_nonneg T.bias.1 (by norm_num)

theorem direct_major {K : Rates} (h : bound K) (T : Tilt) (B : Ring) (i : Axis) :
    Major {x | x ∈ free T B ∧ Interior x.1.1}
      (bill mark (K i)) (T.c * elevation i * fee B /2300) := by
  have hn := elevation_nn i
  have hc := T.bias.1
  unfold free
  split
  · simp only [mem_empty_iff_false,false_and,ofPred_false]
    rw [fee,if_pos (by assumption)]; exact Major.empty.widen (by simp)
  next he =>
    rw [fee,if_neg he]
    have hl := limit_nn B.C.straight
    refine Major.widen (Major.strip B.C.straight B.b ((whole B).strip T)
      (show (0:ℝ) ≤ T.c/2500 by positivity) (show 0 ≤ limit B.C.straight * elevation i by positivity) ?_) ?_
    · rintro x ⟨hx,hR⟩
      have e := (whole B).tag_eq T hx
      exact ⟨x.1.1,hx.2,e,by rw [e]; exact direct h i he hR⟩
    change limit B.C.straight * elevation i * ((1-0)/T.k * (T.c/2500-0)) ≤ _
    rw [sub_zero,sub_zero,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ T.k_pos]
    have n := mul_nonneg (mul_nonneg hc hn) hl
    linarith only [mul_le_mul_of_nonneg_left T.k_low n,n]

end Chart.Rim
end
end N18.Interpolation.LabelLaw.Ball
