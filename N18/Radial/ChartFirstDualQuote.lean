import N18.Radial.ChartFirstDualBudget
import N18.Radial.ChartFirstCap

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Ranked Finset Pay Fixed Bank Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Dual


def denWord (j : Axis) := max 0 (Fixed.den j.1).a

def weights : Fast.Sheet 1 := Fast.Sheet.tabulate fun _ => denWord

theorem weights_ok : weights.atKey 0 = denWord := by
  rw [weights,Fast.Sheet.atKey_ok]

theorem denWord_ok (j : Axis) : real (denWord j) ≤ denom j := by
  rw [denWord,real_max,real_zero]
  exact max_le (denom_nn j) (den_ok j).1

theorem multiplier_nn (k u : Axis → ℤ) (β : ℤ) :
    0 ≤ real (Cap.dual denWord k u β) :=
  real_zero.ge.trans (real_le (le_max_left _ _))

theorem cost (a β : ℤ) : real a * mass β ≤ real (up (a * β) Fixed.Circle.scale) := by
  have e := mixed_ok a β 0 0
  simp only [Pay.mixed,real_zero,zero_mul,add_zero] at e
  exact e

variable (A : ArrayK) (u : Axis → ℤ) (β : ℤ)

def remainder (a : ℤ) (i j : Axis) :=
  max 0 (A i j - down (a * denWord j) Fixed.unit)

theorem rate_bound (a : ℤ) (ha : 0 ≤ real a) (i j : Axis) :
    excessRate (charges A) (real a) i j ≤ real (remainder A a i j) := by
  rw [remainder,real_max,real_zero,real_sub,excessRate]
  exact max_le_max le_rfl (sub_le_sub_left
    ((Fixed.product a _).1.trans (mul_le_mul_of_nonneg_left (denWord_ok j) ha)) _)

theorem quote_ok (i : Axis) :
    bound (charges A) (real (Cap.dual denWord (A i) u β)) (mass β)
      (fun j => mass (u j)) i ≤ real (Cap.quote denWord (A i) u β) := by
  let a := Cap.dual denWord (A i) u β
  change _ ≤ real (up (a*β) Fixed.Circle.scale +
    up (Batch.axisSum fun j => remainder A a i j * max 0 (u j)) Fixed.Circle.scale)
  rw [bound,Batch.axisSum_eq,real_add]
  refine add_le_add (cost a β) (le_trans ?_ (dot_le (remainder A a i) (fun j => max 0 (u j))))
  refine sum_le_sum fun j _ => ?_
  have h : 0 ≤ excessRate (charges A) (real a) i j := le_max_left _ _
  exact (mul_le_mul_of_nonneg_left (mass_le (le_max_right 0 (u j))) h).trans
    (mul_le_mul_of_nonneg_right (rate_bound A a (multiplier_nn _ _ _) i j)
      (mass_nn (le_max_left _ _)))

end Dual

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
