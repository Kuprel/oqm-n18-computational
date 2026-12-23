import N18.Radial.ChartFirstAdaptive

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Mesh Chart.Lattice Ranked Finset Pay Fixed Bank Fast.Refine N18.Interpolation.LabelLaw.Ball.Offers


namespace Dual

/-- A nonnegative multiplier prices the total normalized north mass. The
remaining coefficient is estimated on each cumulative ledger separately. -/
def excessRate (U : Rates) (a : ℝ) (i j : Axis) :=
  max 0 (U i j - a * denom j)

def bound (U : Rates) (a β : ℝ) (D : Axis → ℝ) (i : Axis) :=
  a * β + row (excessRate U a) D i

variable {R : Type} [Fintype R] [LinearOrder R] {X D : R → Axis → ℝ}
    {U W : Rates} {β a : ℝ}

theorem bound_le (hu : ∀ i j, U i j ≤ W i j) (ha : 0 ≤ a)
    (hx : ∀ k i, 0 ≤ X k i) (hd : ∀ k i, X k i ≤ D k i)
    (hw : (∑ j, denom j * combine X j) ≤ β) (b : Bool) (k : R) (i : Axis) :
    row U (Factors.running X b k) i ≤ bound W a β (Factors.running D b k) i := by
  have hw' (l : R) : wins b k l ∈ Icc (0:ℝ) 1 := by
    unfold wins
    split <;> norm_num
  let x := Factors.running X b k
  let d := Factors.running D b k
  have hn (j : Axis) : 0 ≤ x j :=
    sum_nonneg fun l _ => mul_nonneg (hx l j) (hw' l).1
  have ht (j : Axis) : x j ≤ d j :=
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_right (hd l j) (hw' l).1
  have hc (j : Axis) : x j ≤ combine X j :=
    sum_le_sum fun l _ => mul_le_of_le_one_right (hx l j) (hw' l).2
  calc
    _ ≤ ∑ j, (a*(denom j*combine X j) + excessRate W a i j*d j) := by
      refine sum_le_sum fun j _ => ?_
      have he : U i j ≤ a*denom j + excessRate W a i j :=
        (hu i j).trans ((sub_le_iff_le_add'.mp (le_max_right (0:ℝ) _)))
      have eq := mul_le_mul_of_nonneg_right he (hn j)
      rw [add_mul,mul_assoc] at eq
      exact eq.trans (add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc j) (denom_nn j)) ha)
        (mul_le_mul_of_nonneg_left (ht j) (le_max_left _ _)))
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left hw ha) le_rfl

theorem energy_bound {V : R → Axis → ℝ} {a : Bool → R → Axis → ℝ}
    (ht : ∀ i j, U i j = U j i) (hu : ∀ i j, U i j ≤ W i j)
    (ha : ∀ b k i, 0 ≤ a b k i) (hx : ∀ k i, 0 ≤ X k i) (hd : ∀ k i, X k i ≤ D k i)
    (hw : (∑ j, denom j * combine X j) ≤ β)
    (hv : ∀ k i,
      (bound W (a true k i) β (Factors.running D true k) i +
        bound W (a false k i) β (Factors.running D false k) i) / 2 ≤ V k i) :
    applyRates U (combine X) (combine X) ≤ 2 * charge X V := by
  rw [price_identity U X ht]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left ?_ (hx k i)) (by norm_num)
  exact le_trans (div_le_div_of_nonneg_right
    (add_le_add (bound_le hu (ha true k i) hx hd hw true k i)
      (bound_le hu (ha false k i) hx hd hw false k i)) (by norm_num)) (hv k i)

end Dual

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
