import N18.Radial.ChartAllocation

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

open Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

def dotWord (p : L.Sites) (v : Bank.Axis → ℤ) :=
  up (∑ a, L.featureWord p a * v a) Fixed.unit

theorem dotWord_ok (p : L.Sites) {v : Bank.Axis → ℤ} {V : Bank.Axis → ℝ}
    (hn : ∀ a, 0 ≤ V a) (h : ∀ a, V a ≤ real (v a)) :
    (∑ a, H L p a * V a) ≤ mass (L.weight57 p) * real (dotWord L p v) := by
  have m := (sum_product (L.featureWord p) v)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left m (mass_pos (weight_pos L p)).le)
  rw [Finset.mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [← mul_assoc,mul_comm (mass _)]
  exact mul_le_mul (H_bound L p a) (h a) (hn a)
    (mul_nonneg (feature_pos L p a) (mass_pos (weight_pos L p)).le)

def nominalAt (p : L.Sites) :=
  if p.1 = (true,true) then nominal (L.alt p) else Interval.block 0

def target (p : L.Sites) :=
  if p.1 = (true,true) then Mesh.massAt (L.position p) else 0

theorem target_ok (p : L.Sites) : (nominalAt L p).Holds (target L p) := by
  unfold nominalAt target
  split
  · rw [← normalized_at]
    exact nominal_ok (L.alt_ok _)
  · simpa using Interval.block_ok 0

theorem target_weight (p : L.Sites) :
    L.payload p = mass (L.weight57 p) * target L p := by
  rw [← weight_eq,mul_comm]
  rfl

theorem target_nn (p : L.Sites) : 0 ≤ target L p := by
  unfold target
  split
  · rw [← normalized_at]
    exact normalized_nn ((Rat.cast_nonneg.mpr (breaks _).1).trans (L.alt_range _).1)
  · exact le_rfl

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
