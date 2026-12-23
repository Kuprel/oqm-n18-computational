import N18.Radial.ChartFirstBook
import N18.Radial.ChartFirstReceipts
import N18.Radial.ChartFastPayOnce

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset Pay Fixed Fast.Refine


variable {n : ℕ} (w : Fast.Weights) (a : Axis)

def axisWord :=
  if a.1 = w.first then w.low a.2 else if a.1 = w.second then w.high a.2 else 0

theorem axisWord_add (h : w.first ≠ w.second) :
    axisWord w a = (if a.1 = w.first then w.low a.2 else 0) +
      (if a.1 = w.second then w.high a.2 else 0) := by
  rw [axisWord]
  by_cases e : a.1 = w.first
  · simp only [e,if_true,h,if_false,add_zero]
  · simp only [e,if_false,zero_add]

theorem dot_eq (h : w.first ≠ w.second) (v : Axis → ℤ) :
    w.dot v = up (∑ i, axisWord w i * v i) Fixed.unit := by
  change Batch.sparse w.first w.second w.low w.high v = _
  rw [Batch.sparse,Batch.slots_eq,Batch.slots_eq]
  conv_rhs =>
    arg 1
    rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [axisWord_add w _ h,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',
    Finset.mem_univ,if_true]

theorem deposit_eq (h : w.first ≠ w.second) (B : Batch.Ledger n) (k j : Fin n) (m : ℤ) :
    (B.deposit k (w.atom 0) m).atKey j a = B.atKey j a +
      if k = j then prodUp m (axisWord w a) else 0 := by
  by_cases e : m = 0
  · subst m
    simp only [Batch.Ledger.deposit,if_true,(Batch.Ledger.times_zero _).2,ite_self,add_zero]
  rw [Batch.Ledger.deposit,if_neg e,Batch.Ledger.scatter_all,Batch.Ledger.scatter_all,axisWord]
  simp only [Fast.Weights.atom,eq_comm (a:=w.first),eq_comm (a:=w.second)]
  by_cases f : k = j
  · by_cases g : a.1 = w.first
    · simp [f,g,h]
    · simp only [f,g,true_and,if_false,if_true,add_zero]
      split <;> simp [Batch.Ledger.times_zero]
  · simp [f]

theorem update_eq (h : w.first ≠ w.second) (B : Fast.Sheet n) (s : Fast.Piece n) (j : Fin n) :
    (B.update w s).atKey j a = B.atKey j a + s.see.allocate w.weight j (axisWord w a) := by
  rw [Fast.Sheet.key_ok,Fast.Sheet.update_ok _ _ _ 0,Batch.Ledger.update,
    deposit_eq w a h,deposit_eq w a h,Share.allocate,add_assoc]
  rfl

theorem dot_bound (h : w.first ≠ w.second) (v : Axis → ℤ) (hv : ∀ i, 0 ≤ real (v i))
    {H : Axis → ℝ} (hb : ∀ i, H i ≤ real (axisWord w i)) :
    (∑ i, H i * real (v i)) ≤ real (w.dot v) := by
  rw [dot_eq w h]
  exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hb i) (hv i))
    (sum_product _ _)

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
