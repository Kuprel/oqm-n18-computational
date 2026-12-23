import N18.Radial.ChartTinyRemoval

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers


open Phase

def level (i : Fin 9) := (catalogue (toKey i)).m
def tent (i : Fin 9) (R : Frame) := (catalogue (toKey i)).node.weight (zed R)
def tone (v : Axis → ℝ) (R : Frame) (i : Fin 9) :=
  ∑ s : Slot, slot R s * v (toKey i,s)

theorem tent_nn (i : Fin 9) (R : Frame) : 0 ≤ tent i R :=
  (Node.range _ (node_valid (toKey i)) (zed R)).1

theorem tent_one (R : Frame) : (∑ i, tent i R) = 1 := by
  have h : ∀ i, sizeFee false (toKey i) = 1 := by
    intro i
    simp [sizeFee,toKey,i.isLt]
  simpa only [tent,h,mul_one,Bool.false_eq_true,if_false] using sum_weights false (zed R)

set_option maxHeartbeats 1000000 in
theorem tent_height (R : Frame) :
    (∑ i, tent i R * (level i:ℝ)) = Hats.height R := by
  have a : Hats.ramp 0 |zed R| = |zed R| := by
    rw [Hats.ramp,sub_zero,max_eq_left (abs_nonneg _)]
  have b : Hats.ramp 1 |zed R| = 0 := max_eq_right (sub_nonpos.mpr (zed_bound R))
  norm_num [Fin.sum_univ_succ,tent,level,toKey,catalogue,Key.node,Node.weight,
    Hats.height,Hats.hat,Hats.rise,a,b]
  ring

theorem primary_mix (v : Axis → ℝ) (R : Frame) :
    bill mark v (northTag R) = ∑ i, tent i R * tone v R i := by
  rw [bill,Fintype.sum_prod_type]
  symm
  refine Fintype.sum_of_injective toKey
    (fun _ _ h => Fin.ext (congrArg (fun i : Fin 22 => i.val) h)) _ _ ?_ ?_
  · intro j hj
    have h : ¬ j.val < 9 := fun g => hj ⟨⟨j.val,g⟩,rfl⟩
    refine sum_eq_zero fun s _ => ?_
    rw [mark_secondary (show partner (j,s) from le_of_not_gt h)
      (show primary (northTag R) from rfl),zero_mul]
  intro i
  rw [tone,mul_sum]
  refine sum_congr rfl fun s _ => ?_
  simp only [mark,feature,columnValue,northTag,tag,(toKey_north _).1,(toKey_north _).2,
    if_true,tent,Node.component,mul_assoc]

theorem primary_gap (v : Axis → ℝ) (R : Frame) (B L : ℝ) :
    bill mark v (northTag R) - (B + L * Hats.height R) =
      ∑ i, tent i R * (tone v R i - (B + L * (level i:ℝ))) := by
  rw [primary_mix,← tent_height]
  simp only [mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,tent_one,one_mul]
  congr 2
  rw [mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem primary_line {v : Axis → ℝ} {R : Frame} {B L : ℝ}
    (h : ∀ i, 0 < tent i R → tone v R i ≤ B + L * (level i:ℝ)) :
    bill mark v (northTag R) ≤ B + L * Hats.height R := by
  rw [← sub_nonpos, primary_gap]
  refine sum_nonpos fun i _ => ?_
  rcases (tent_nn i R).eq_or_lt with e|e
  · rw [← e,zero_mul]
  exact mul_nonpos_of_nonneg_of_nonpos e.le (sub_nonpos.mpr (h i e))

theorem primary_rate {v : Axis → ℝ} {R : Frame} {L : ℝ}
    (h : ∀ i, 0 < tent i R → tone v R i ≤ L * (level i:ℝ)) :
    bill mark v (northTag R) ≤ L * Hats.height R := by
  simpa only [zero_add] using primary_line (v := v) (R := R) (B := 0) (L := L)
    (by simpa only [zero_add] using h)

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
