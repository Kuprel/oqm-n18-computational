import N18.Radial.LongitudeTensor
import N18.Radial.ThresholdEven

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Phase


def cell (k : Bool) (A B C : ℝ) (i j : Slot) :=
  (if i.1 = j.1 then 2*A else 2*B) +
    C * (1-3*extra k) * linearSlot i.2 j.2 +
    C * (2*extra k) * squareSlot i.2 j.2

theorem cell_nn (k : Bool) {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (i j : Slot) : 0 ≤ cell k A B C i j := by
  have he : 0 ≤ 1-3*extra k := by cases k <;> norm_num [extra]
  have ht : 0 ≤ 2*extra k := by cases k <;> norm_num [extra]
  unfold cell
  refine add_nonneg (add_nonneg ?_ (mul_nonneg (mul_nonneg hc he) (linear_nn _ _)))
    (mul_nonneg (mul_nonneg hc ht) (square_nn _ _))
  split <;> positivity

def flat (k : Bool) (A B C : ℝ) (R S : Frame) :=
  A*(1+x R*x S)+B*(1-x R*x S)+
    C*(1-(1+extra k)*x2 R*x2 S+extra k*x4 R*x4 S)

theorem tensor_cell (k : Bool) (A B C : ℝ) (R S : Frame) :
    tensor R S (cell k A B C) = flat k A B C R S := by
  unfold cell
  rw [tensor_add,tensor_add,tensor_scalar,tensor_scalar,
    tensor_left R S (fun s t => if s=t then 2*A else 2*B),side_average,
    tensor_right R S linearSlot,tensor_right R S squareSlot,linear_average,square_average]
  unfold flat
  ring

open Threshold

theorem folded (k : Bool) (A B C : ℝ) (R S : Frame) :
    (angular k A B C R S + angular k A B C (mirror*R) S) / 2 =
      tensor R S (cell k A B C) := by
  have hx : x (mirror*R) = x R := by
    simp only [x,mirror_axial.fixed,mirror_east]
  have hy : y (mirror*R) = -y R := by
    simp only [y,mirror_axial.fixed,mirror_north,mul_neg]
  have hx₂ : x2 (mirror*R) = x2 R := by simp only [x2,hx,hy,neg_sq]
  have hy₂ : y2 (mirror*R) = -y2 R := by simp only [y2,hx,hy,mul_neg]
  have hx₄ : x4 (mirror*R) = x4 R := by simp only [x4,hx₂,hy₂,neg_sq]
  have hy₄ : y4 (mirror*R) = -y4 R := by simp only [y4,hx₂,hy₂,mul_neg]
  simp only [tensor_cell,flat,angular,pattern,twice_factor,four_factor,cosine,hx,hy,hx₂,hy₂,hx₄,hy₄]
  ring

end Phase
end
end N18.Interpolation.LabelLaw.Ball
