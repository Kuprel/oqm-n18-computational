import N18.Radial.ChartMidAffine

namespace N18.Interpolation.Shells
open MeasureTheory Set
noncomputable section

namespace Moment


variable {n k : ℕ} {P B : Rect n (k+1)} {δ : ℝ} {u : V k}

theorem coord_one (hu : normSq u ≤ 1) (j : Fin k) : |u j| ≤ 1 := by
  have h : u j ^ 2 ≤ normSq u :=
    Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  exact abs_le.mpr ⟨by nlinarith only [h.trans hu],by nlinarith only [h.trans hu]⟩

theorem head_one (hu : normSq u ≤ 1) (j : Fin (k+1)) : |head 1 u j| ≤ 1 := by
  cases j using Fin.cases
  · norm_num [head]
  · simpa only [head,Fin.cons_succ] using coord_one hu _

theorem rounded_row (h : ∀ i j, |P i j - B i j| ≤ δ) (hu : normSq u ≤ 1) (i : Fin n) :
    |act P (head 1 u) i - act B (head 1 u) i| ≤ (k+1:ℝ)*δ := by
  simp only [act,inner,← Finset.sum_sub_distrib,← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g:=fun _ => δ) (fun j _ => ?_)).trans_eq (by simp)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (head_one hu j)).trans (h i j)

theorem rounded_dot (hδ : 0 ≤ δ) (h : ∀ i j, |P i j - B i j| ≤ δ)
    (hu : normSq u ≤ 1) {x : V n} (hx : l1 x ≤ 4) :
    inner x (act P (head 1 u)) - inner x (act B (head 1 u)) ≤ 4*((k+1:ℝ)*δ) := by
  rw [← dot_sub,inner]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hx (by positivity))
  rw [l1,Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => (le_abs_self _).trans ?_
  rw [abs_mul,Pi.sub_apply]
  exact mul_le_mul_of_nonneg_left (rounded_row h hu i) (abs_nonneg _)

end Moment
end
end N18.Interpolation.Shells
