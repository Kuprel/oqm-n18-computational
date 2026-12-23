import N18.Radial.ChartTinyNodal
import N18.Radial.ChartTinyTwins
import N18.Radial.ChartMidNorth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Cap
open Pole

def elevation (i : Axis) : ℝ := if i.1.val < 9 then (catalogue i.1).m else 0

def debitRate (i : Axis) := elevation i / 3

theorem elevation_nn (i : Axis) : 0 ≤ elevation i := by
  have h : ∀ j : Fin 22, (0:ℚ) ≤ (catalogue j).m := by decide +kernel
  unfold elevation
  split
  · exact_mod_cast h i.1
  exact le_rfl

theorem debit_other (i : Axis) (hi : partner i) : debitRate i = 0 := by
  rw [debitRate,elevation,if_neg (not_lt.mpr hi),zero_div]

theorem debit_north (R : Frame) : bill mark debitRate (northTag R) ≤ 1/3 * Hats.height R := by
  apply primary_rate
  intro i _
  have e (s : Slot) : debitRate (toKey i,s) = level i / (3:ℝ) := by
    simp [debitRate,elevation,toKey,level,i.isLt]
  rw [tone]
  simp only [e,← Finset.sum_mul,slot_one]
  exact le_of_eq (by ring)

theorem mark_one (s b : Bool) {R : Frame} (hR : Interior R) :
    (∑ i : Axis, mark i (tag s b R)) = 1 := by
  obtain ⟨i,hi⟩ := Mid.spans (x := Hats.height R) ⟨hR.height.1,hR.height.2.le⟩
  have h := Lattice.hat_sum s b i hi (fun _ => 1)
  simp only [one_mul,blend,mul_one,sub_add_cancel] at h
  have e (j : Axis) : mark j (tag s b R) =
      Bank.hat j.1 s b (Hats.height R)*slot R j.2 := by
    simp only [mark,feature,columnValue,tag,Bank.hat,Node.component,Node.weight,
      Key.node,Hats.height,ite_mul,zero_mul]
  rw [Fintype.sum_prod_type]
  simp only [e,← Finset.mul_sum,slot_one,mul_one]
  exact h

def bound (K : Rates) := ∀ i j, partner j → K i j ≤ 200 * elevation i

theorem direct {K : Rates} (h : bound K) (i : Axis)
    {s b : Bool} (ho : (s,b) ≠ (true,true)) {R : Frame} (hR : Interior R) :
    bill mark (K i) (tag s b R) ≤ 200 * elevation i := by
  calc
    _ ≤ ∑ j : Axis, mark j (tag s b R) * (200 * elevation i) := by
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : partner j
      · exact mul_le_mul_of_nonneg_left (h i j hj) (mark_nn _ _)
      rw [mark_none hj (show ¬primary (tag s b R) from ho),zero_mul,zero_mul]
    _ = _ := by rw [← Finset.sum_mul,mark_one s b hR,one_mul]

def whole (B : Ring) : Sector := ⟨B,0,1,zero_le_one⟩
def shift (T : Tilt) (B : Ring) :=
  if (B.C.straight,B.b) = (true,true) then 0 else T.c/8000
def free (T : Tilt) (B : Ring) :=
  if (B.C.straight,B.b) = (true,true) then (∅ : Set Table)
  else (whole B).area T 0 (T.c/8000)

theorem shift_nn (T : Tilt) (B : Ring) : 0 ≤ shift T B := by
  unfold shift
  split
  · exact le_rfl
  exact div_nonneg T.bias.1 (by norm_num)

theorem direct_major {K : Rates} (h : bound K) (T : Tilt) (B : Ring) (i : Axis) :
    Major {x | x ∈ free T B ∧ Interior x.1.1}
      (bill mark (K i)) (T.c * elevation i /36) := by
  have hn := elevation_nn i
  have hc := T.bias.1
  unfold free
  split
  · simp only [mem_empty_iff_false,false_and,ofPred_false]
    exact Major.empty.widen (by positivity)
  next he =>
    refine Major.widen (Major.strip B.C.straight B.b ((whole B).strip T)
      (show (0:ℝ) ≤ T.c/8000 by positivity) (show 0 ≤ 200 * elevation i by positivity) ?_) ?_
    · rintro x ⟨hx,hR⟩
      have e := (whole B).tag_eq T hx
      exact ⟨x.1.1,hx.2,e,by rw [e]; exact direct h i he hR⟩
    change 200 * elevation i * ((1-0)/T.k * (T.c/8000-0)) ≤ _
    rw [sub_zero,sub_zero,div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ T.k_pos]
    linarith only [mul_le_mul_of_nonneg_left T.k_low (mul_nonneg hc hn),mul_nonneg hc hn]

end Cap


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
