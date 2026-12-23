import N18.Radial.ChartResponse

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Lattice.Layout
open Real Mesh Fixed Fixed.Circle

open Phase N18.Interpolation.LabelLaw.Ball.Offers
variable (L : Layout)

def alt (p : L.Sites) := (L.heights p.2.1.1 p.2.1.2.val).1

def az (p : L.Sites) (r : Slot) :=
  (Interval.angular (L.bearing p.2.2.val) L.horizontal r).b

def lowerWord (p : L.Sites) (r : Slot) :=
  prodUp (leftSize p.1.1 p.1.2 p.2.1.1 (L.alt p)) (L.az p r)

def upperWord (p : L.Sites) (r : Slot) :=
  prodUp (rightSize p.1.1 p.1.2 p.2.1.1 (L.alt p) (L.vertical p.2.1.1)) (L.az p r)

def featureWord (p : L.Sites) (a : Bank.Axis) : ℤ :=
  if a.1 = L.first p then L.lowerWord p a.2
  else if a.1 = L.second p then L.upperWord p a.2
  else 0

theorem alt_ok (p : L.Sites) : (L.alt p).Holds (sin (L.position p)) :=
  (L.heights_ok _ (Nat.le_of_lt_succ p.2.1.2.isLt)).1

theorem alt_range (p : L.Sites) :
    sin (L.position p) ∈ Icc (z p.2.1.1.val:ℝ) (z (p.2.1.1.val+1):ℝ) :=
  L.height_range _ (Nat.le_of_lt_succ p.2.1.2.isLt)

theorem az_bound (p : L.Sites) (r : Slot) :
    majorFactor r L.dx (L.phase p) ≤ real (L.az p r) :=
  (Interval.angular_ok (L.bearing_ok (Nat.le_of_lt_succ p.2.2.isLt)) L.horizontal_ok r).2

theorem feature_bound (p : L.Sites) (a : Bank.Axis) :
    L.response p a.1 a.2 ≤ real (L.featureWord p a) := by
  have u := L.az_bound p a.2
  have v : 0 ≤ majorFactor a.2 L.dx (L.phase p) :=
    add_nonneg (factor_nn _ _) (by positivity)
  rw [featureWord]
  split
  · next h =>
    rw [h,L.on_left]
    exact prod_le (left_bound _ _ _ (L.alt_range p) (L.alt_ok p)) u (le_max_left _ _) v
  split
  · next h =>
    rw [h,L.on_right]
    exact prod_le (right_bound _ _ _ (L.alt_range p) (L.alt_ok p) (L.vertical_ok _)
      (L.dy_pos _).le) u (le_max_left _ _) v
  · rw [L.on_rest _ _ _ (by assumption) (by assumption),real_zero]

theorem weighted (p : L.Sites) (a : Bank.Axis) :
    Bank.components (L.columns p) a ≤ real (L.featureWord p a) * L.weight p :=
  mul_le_mul_of_nonneg_right (L.feature_bound p a) (L.weights.positive _).le

end Chart.Lattice.Layout
end
end N18.Interpolation.LabelLaw.Ball
