import N18.Radial.ChartBranchDiag

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


/-- Only downward curvature counts on the diagonal. -/
def enclosure (U H : Hessian) :=
  (∀ i, -U i i ≤ H i i) ∧ ∀ i j, i ≠ j → |H i j| ≤ U i j

def charge (U : Hessian) : Point := fun i => ∑ j, (U i j+U j i)/2

variable {H U : Hessian}

theorem charge_nonneg (hn : ∀ i j, 0 ≤ U i j) (i : Pair) : 0 ≤ charge U i :=
  sum_nonneg fun _ _ => div_nonneg (add_nonneg (hn _ _) (hn _ _)) two_pos.le

theorem enclosure.entry (h : enclosure U H) (u : Point) (i j : Pair) :
    -(U i j * (u i)^2 / 2) + -(U i j * (u j)^2 / 2) ≤ H i j * u i * u j := by
  by_cases e : i = j
  · subst j
    linarith only [mul_le_mul_of_nonneg_right (h.1 i) (sq_nonneg (u i))]
  · have b := h.2 i j e
    have a := (abs_nonneg _).trans b
    have k := mul_le_mul_of_nonneg_right b (abs_nonneg (u i*u j))
    rw [← abs_mul] at k
    have w : 2*|u i*u j| ≤ (u i)^2 + (u j)^2 := by
      rw [abs_mul]
      linarith only [sq_nonneg (|u i|-|u j|),sq_abs (u i),sq_abs (u j)]
    linarith only [(abs_le.mp k).1,mul_le_mul_of_nonneg_left w a]

theorem enclosure.quad (h : enclosure U H) (x y : Point) :
    -cost (charge U) x y ≤ quadratic H (y-x) := by
  have e : -cost (charge U) x y =
      ∑ i, ∑ j, (-(U i j * ((y-x) i)^2 / 2) + -(U i j * ((y-x) j)^2 / 2)) := by
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun i j => -(U i j * ((y-x) j)^2 / 2)),← sum_add_distrib]
    simp only [cost,charge,← sum_neg_distrib,sum_mul,← sum_add_distrib,Pi.sub_apply]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    ring
  rw [e]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => h.entry _ _ _

end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
