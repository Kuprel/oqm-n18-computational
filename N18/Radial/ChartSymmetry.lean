import N18.Radial.ChartMatrix
import N18.Radial.ChartKnown

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open Phase N18.Interpolation.LabelLaw.Ball.Offers Finset

def rule (r : ℝ) (ps : List Patch) : Rates :=
  fun i j => blend r (rates true lowPairs i j) (rates false ps i j)

def both (r : ℝ) (ps : List Patch) : Rates :=
  fun i j => rule r ps i j + rule r ps j i

theorem scale_eq (a : ℝ) (U : Rates) (X Y : Axis → ℝ) :
    applyRates (fun i j => a * U i j) X Y = a * applyRates U X Y := by
  simp only [applyRates,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem turn (U : Rates) (X Y : Axis → ℝ) :
    applyRates (fun i j => U j i) X Y = applyRates U Y X := by
  simp only [applyRates,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

variable {K : Type} {ps : List Patch}

theorem rule_eq (r : ℝ) (hp : ps.all matchPair = true) (H : K → Slices) (i j : K) :
    applyRates (rule r ps) (components (H i)) (components (H j)) = contribution H r ps (i,j) := by
  have he : rule r ps = (fun k l => (1-r)*rates true lowPairs k l) +
      (fun k l => r*rates false ps k l) := rfl
  rw [he,add_eq,scale_eq,scale_eq,rates_eq true known_zero,rates_eq false hp]
  rfl

theorem both_eq (r : ℝ) (hp : ps.all matchPair = true) (H : K → Slices) (i j : K) :
    applyRates (both r ps) (components (H i)) (components (H j)) =
      contribution H r ps (i,j) + contribution H r ps (j,i) := by
  have he : both r ps = rule r ps + fun k l => rule r ps l k := rfl
  rw [he,add_eq,turn (rule r ps),rule_eq r hp H i j,rule_eq r hp H j i]

theorem both_nn {r : ℝ} (hr : r ∈ Icc (0:ℝ) 1) (hp : ps.all Patch.check = true) (i j : Axis) :
    0 ≤ both r ps i j := by
  have h (k l) := blend_nonneg hr.1 hr.2
    (rates_nn true ((Bool.and_eq_true _ _).mp low_check).1 k l) (rates_nn false hp k l)
  exact add_nonneg (h i j) (h j i)

end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball
