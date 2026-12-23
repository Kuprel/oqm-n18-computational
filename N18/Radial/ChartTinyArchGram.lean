import N18.Radial.ChartTinyArchSplitFinish
import N18.Radial.ChartTinyDeltaGram

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Column
open TinyNative.Delta.Rank

open Finset

def single (X : IntRows) (k : ℕ) (i : Axis) :=
  (Rank.raw (basis X i) k : ℝ) / (denomination : ℝ)

theorem product_eq (X : IntRows) (i j : Axis) :
    (Rank.product X i j:ℝ) =
      (Rank.coordinates.map fun k => single X k i * single X k j).sum := by
  unfold Rank.product Rank.dot
  generalize Rank.coordinates = ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,Int.cast_add,add_div, Rat.cast_add,ih]
    simp only [single,Rat.cast_div,Rat.cast_mul,Rat.cast_intCast, Int.cast_mul, div_mul_div_comm]

theorem gram_nn (X : IntRows) (m : Axis → ℝ) :
    0 ≤ ∑ i, ∑ j, (Rank.product X i j:ℝ) * m i * m j := by
  simp_rw [product_eq]
  generalize Rank.coordinates = ks
  induction ks with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons,List.sum_cons,add_mul,sum_add_distrib]
    refine add_nonneg ?_ ih
    have h := sq_nonneg (∑ i, single X k i * m i)
    rw [sq,sum_mul] at h
    simp only [mul_sum] at h
    refine h.trans (sum_le_sum fun i _ => sum_le_sum fun j _ => le_of_eq ?_)
    ring

theorem face_balance (D m : Axis → ℝ) (hm : ∀ i, m (Cap.swap i) = m i) :
    (∑ i, ∑ j : Axis,
      (if i.1 = j.1 ∧ i.2.2 = j.2.2 then D i / 2 else 0) * m i * m j) =
    ∑ i, D i * m i ^ 2 := by
  refine sum_congr rfl fun i _ => ?_
  have eq (j : Axis) :
      (if i.1 = j.1 ∧ i.2.2 = j.2.2 then D i / 2 else 0) =
      (if i = j then D i / 2 else 0) + (if Cap.swap i = j then D i / 2 else 0) := by
    rcases i with ⟨a,b,c⟩
    rcases j with ⟨d,e,f⟩
    cases b <;> cases e <;> simp [Cap.swap]
  simp_rw [eq]
  simp only [add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq,Finset.mem_univ,if_true,hm]
  ring

end Column

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
