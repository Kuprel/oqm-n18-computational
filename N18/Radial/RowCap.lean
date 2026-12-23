import N18.Radial.Peel

namespace N18.Interpolation.Ranked
noncomputable section

open Finset

variable {I : Type} [Fintype I]

/-- Certify the value of filling the largest rates first, including ties
and the case where the available mass does not exhaust the budget. -/
theorem greedy_bound {y g cap rate : I → ℝ} {δ r₀ : ℝ}
    (hy : ∀ i, 0 ≤ y i) (hu : ∀ i, y i ≤ cap i)
    (size : ∑ i, y i ≤ δ)
    (high : ∀ i, r₀ < rate i → g i = cap i)
    (low : ∀ i, rate i < r₀ → g i = 0)
    (level : r₀ = 0 ∨ (0 < r₀ ∧ ∑ i, g i = δ)) :
    ∑ i, rate i * y i ≤ ∑ i, rate i * g i := by
  have offset : r₀ * (∑ i, y i) ≤ r₀ * (∑ i, g i) := by
    rcases level with h|⟨h,hg⟩
    · simp [h]
    · rw [hg]
      exact mul_le_mul_of_nonneg_left size h.le
  have diff : ∑ i, (rate i - r₀) * y i ≤ ∑ i, (rate i - r₀) * g i := by
    refine sum_le_sum fun i _ => ?_
    rcases lt_trichotomy (rate i) r₀ with h|h|h
    · rw [low i h, mul_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h.le) (hy i)
    · simp [h]
    · rw [high i h]
      exact mul_le_mul_of_nonneg_left (hu i) (sub_nonneg.mpr h.le)
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at diff
  linarith only [diff, offset]

/-- Transfer the budget from labels to their feature masses. -/
theorem moment_budget {K : Type} [Fintype K] {H : K → I → ℝ}
    {w e s : K → ℝ} {u : I → ℝ} {δ a : ℝ}
    (hs : ∀ i, 0 ≤ s i) (hs' : ∀ i, s i ≤ 1)
    (he : ∀ i, 0 ≤ e i) (ha : 0 ≤ a)
    (row : ∀ i, (∑ j, H i j * u j) ≤ a * w i + e i)
    (size : ∑ i, s i * w i ≤ δ) :
    ∑ j, (∑ i, H i j * s i) * u j ≤ a * δ + ∑ i, e i := by
  simp only [sum_mul]
  rw [sum_comm]
  have id (i : K) (j : I) : H i j * s i * u j = s i * (H i j * u j) := by ring
  calc
    _ = ∑ i, s i * (∑ j, H i j * u j) := by simp only [id, mul_sum]
    _ ≤ ∑ i, (a * (s i * w i) + e i) := by
      refine sum_le_sum fun i _ => ?_
      refine le_trans (mul_le_mul_of_nonneg_left (row i) (hs i)) ?_
      rw [mul_add, mul_left_comm (s i) a]
      exact add_le_add le_rfl (mul_le_of_le_one_left (he i) (hs' i))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left size ha) le_rfl

/-- Features with zero budget weight are charged at full capacity.
The other features share the budget through a single threshold rate. -/
theorem row_cap {x u cap price rate g z : I → ℝ} {δ r₀ : ℝ}
    (hx : ∀ i, 0 ≤ x i) (hu : ∀ i, 0 ≤ u i)
    (hc : ∀ i, x i * u i ≤ cap i) (size : ∑ i, x i * u i ≤ δ)
    (row : ∀ i, price i * x i ≤ rate i * (x i * u i) + z i)
    (high : ∀ i, r₀ < rate i → g i = cap i)
    (low : ∀ i, rate i < r₀ → g i = 0)
    (level : r₀ = 0 ∨ (0 < r₀ ∧ ∑ i, g i = δ)) :
    ∑ i, price i * x i ≤ (∑ i, rate i * g i) + ∑ i, z i := by
  have b := greedy_bound (fun i => mul_nonneg (hx i) (hu i)) hc size high low level
  refine le_trans (sum_le_sum (s := univ) fun i _ => row i) ?_
  rw [sum_add_distrib]
  exact add_le_add b le_rfl

#print axioms greedy_bound
#print axioms moment_budget
#print axioms row_cap
end
end N18.Interpolation.Ranked
