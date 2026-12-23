import N18.Radial.ChartShare

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Pay
open Fixed Ranked Finset

open Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers

variable (L : Layout)

theorem weight_pos (p : L.Sites) : 0 < L.weight57 p :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

theorem weight_eq (p : L.Sites) : L.weight p = mass (L.weight57 p) := (mass_ok _).symm

def H (p : L.Sites) := Bank.components (L.columns p)

theorem H_bound (p : L.Sites) (a : Bank.Axis) :
    H L p a ≤ real (L.featureWord p a) * mass (L.weight57 p) := by
  rw [← weight_eq]
  exact L.weighted p a

theorem feature_pos (p : L.Sites) (a : Bank.Axis) : 0 ≤ real (L.featureWord p a) :=
  (L.response_nn _ _ _).trans (L.feature_bound p a)

variable {R : Type} [LinearOrder R] (S : L.Sites → Share R)

def valid := ∀ p, (S p).good (L.weight57 p)

def assigned (h : valid L S) (p : L.Sites) := Share.split (weight_pos L p) (h p)

def allocation (k : R) (a : Bank.Axis) :=
  ∑ p, (S p).allocate (L.weight57 p) k (L.featureWord p a)

theorem allocate_ok (h : valid L S) (k : R) (a : Bank.Axis) :
    (∑ p, H L p a * (assigned L S h p).weights k) ≤ mass (allocation L S k a) := by
  rw [allocation,mass_sum]
  refine sum_le_sum fun p _ => ?_
  exact (mul_le_mul_of_nonneg_right (H_bound L p a) ((assigned L S h p).nonneg k)).trans
    (Share.alloc_bound (weight_pos L p) (h p) k (L.featureWord p a))

theorem allocate_nn (h : valid L S) (k : R) (a : Bank.Axis) :
    0 ≤ mass (allocation L S k a) :=
  (sum_nonneg fun p _ => mul_nonneg (L.columns_pos p a)
    ((assigned L S h p).nonneg k)).trans (allocate_ok L S h k a)

end Chart.Pay
end
end N18.Interpolation.LabelLaw.Ball
