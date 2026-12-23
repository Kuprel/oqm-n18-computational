import N18.Radial.ChartDirectNode
import N18.Radial.ChartBatchQuote

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.First
open Ranked Bank Finset N18.Interpolation.LabelLaw.Ball.Offers


/-- A selected subset gives a nonnegative moment for each feature and price layer.
The two cumulative prices charge exactly the symmetrized pair mass. -/
def combine {R : Type} [Fintype R] (X : R → Axis → ℝ) (i : Axis) := ∑ k, X k i

def row (U : Rates) (Y : Axis → ℝ) (i : Axis) := ∑ j, U i j * Y j

variable {R : Type} [Fintype R] (U : Rates) (X : R → Axis → ℝ)

theorem combine_right (Y : Axis → ℝ) :
    applyRates U Y (combine X) = ∑ k, applyRates U Y (X k) := by
  have e (i : Axis) :
      (∑ j, U i j * combine X j) = ∑ k, ∑ j, U i j * X k j := by
    simp only [combine,mul_sum]
    exact sum_comm
  simp only [applyRates,e,mul_sum]
  exact sum_comm

theorem combine_left (Y : Axis → ℝ) :
    applyRates U (combine X) Y = ∑ k, applyRates U (X k) Y := by
  simp only [applyRates,combine,sum_mul]
  exact sum_comm

variable [LinearOrder R]

theorem bill_running (b : Bool) (k : R) :
    (∑ i, X k i * row U (Factors.running X b k) i) =
      ∑ l, applyRates U (X k) (X l) * wins b k l := by
  let Y := fun l j => X l j * wins b k l
  change applyRates U (X k) (combine Y) = _
  rw [combine_right]
  refine sum_congr rfl fun l _ => ?_
  simp only [applyRates,Y,sum_mul,mul_assoc]

def charge (X V : R → Axis → ℝ) := ∑ k, ∑ i, X k i * V k i

def ratesAt (U : Rates) (X : R → Axis → ℝ) (k : R) (i : Axis) :=
  (row U (Factors.running X true k) i + row U (Factors.running X false k) i) / 2

theorem bill_double :
    2 * charge X (ratesAt U X) =
      ∑ k, ∑ l, applyRates U (X k) (X l) * (wins true k l + wins false k l) := by
  have e (x a b : ℝ) : 2 * (x * ((a+b)/2)) = x*a + x*b := by ring
  simp only [charge,ratesAt,mul_sum,e,sum_add_distrib,bill_running]
  simp only [mul_add,sum_add_distrib]

theorem price_identity (h : ∀ i j, U i j = U j i) :
    applyRates U (combine X) (combine X) = 2 * charge X (ratesAt U X) := by
  have t (k l : R) : applyRates U (X l) (X k) = applyRates U (X k) (X l) := by
    have he : (fun i j => U j i) = U := funext fun i => funext fun j => h j i
    exact he ▸ turn U (X k) (X l) |>.symm
  let B := fun k l => applyRates U (X k) (X l) * (wins true k l + wins false k l)
  have both (k l : R) : B k l + B l k = 2 * applyRates U (X k) (X l) := by
    unfold B
    rw [t l k]
    rcases lt_trichotomy k l with g|g|g
    · simp [wins,g,g.ne,g.ne',not_lt.mpr g.le]; ring
    · subst l; simp [wins]; ring
    · simp [wins,g,g.ne,g.ne',not_lt.mpr g.le]; ring
  have e : (∑ k, ∑ l, B k l) + (∑ k, ∑ l, B k l) =
      2 * applyRates U (combine X) (combine X) := by
    conv_lhs => rhs; rw [sum_comm]
    rw [combine_left]
    simp only [← sum_add_distrib,both,combine_right,mul_sum]
  rw [bill_double]
  change _ = ∑ k, ∑ l, B k l
  linarith only [e]

end Chart.First
end
end N18.Interpolation.LabelLaw.Ball
