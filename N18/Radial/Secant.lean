import N18.Radial.RowCap

namespace N18.Interpolation.Ranked.Secant
noncomputable section
open Finset

/-- The secant slope of the positive-part function between two prices.
At a constant price use the right derivative. -/
def share (d x y : ℝ) : ℝ :=
  if d ≤ x then 1 else if y ≤ d then 0 else (y-d)/(y-x)

theorem share_bounds {d x y : ℝ} : share d x y ∈ Set.Icc (0:ℝ) 1 := by
  unfold share
  split
  · norm_num
  split
  · norm_num
  rename_i h g
  have hx : x < d := lt_of_not_ge h
  have hy : d < y := lt_of_not_ge g
  have e := sub_pos.mpr (hx.trans hy)
  exact ⟨div_nonneg (sub_nonneg.mpr hy.le) e.le, (div_le_iff₀ e).mpr (by linarith)⟩

theorem upper {d u v x y : ℝ} (hu : u ≤ x) (hv : v ≤ y) (he : u ≤ v) :
    max (v-d) 0 - max (u-d) 0 ≤ share d x y * (v-u) := by
  unfold share
  split
  · rw [one_mul]
    rcases le_total (v-d) 0 with h|h
    · rw [max_eq_right h]
      exact (sub_nonpos.mpr (le_max_right _ _)).trans (sub_nonneg.mpr he)
    rw [max_eq_left h]
    linarith only [le_max_left (u-d) (0:ℝ)]
  rename_i h
  have hx : x < d := lt_of_not_ge h
  rw [max_eq_right (sub_nonpos.mpr (hu.trans hx.le)), sub_zero]
  split
  · rename_i hy
    rw [zero_mul,max_eq_right (sub_nonpos.mpr (hv.trans hy))]
  rename_i g
  have hy : d < y := lt_of_not_ge g
  have e := sub_pos.mpr (hx.trans hy)
  rw [div_mul_eq_mul_div]
  apply max_le
  · rw [le_div_iff₀ e]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr hx.le),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hy.le)]
  · exact div_nonneg (mul_nonneg (sub_nonneg.mpr hy.le) (sub_nonneg.mpr he)) e.le

/-- Values above the second label's cost are charged incrementally as the
first labels are added. Both endpoint prices can be rounded upwards. -/
theorem sweep {n : ℕ} {d : ℝ} {r x y : ℕ → ℝ} (hd : 0 ≤ d)
    (hr : ∀ k < n, 0 ≤ r k)
    (lo : ∀ k < n, ∑ i ∈ range k, r i ≤ x k)
    (hi : ∀ k < n, ∑ i ∈ range (k+1), r i ≤ y k) :
    max ((∑ i ∈ range n, r i) - d) 0 ≤
      ∑ k ∈ range n, share d (x k) (y k) * r k := by
  induction n with
  | zero => simp [max_eq_right (neg_nonpos.mpr hd)]
  | succ n ih =>
    have h := ih (fun i hi' => hr i (Nat.lt_succ_of_lt hi'))
      (fun i hi' => lo i (Nat.lt_succ_of_lt hi'))
      (fun i hi' => hi i (Nat.lt_succ_of_lt hi'))
    have e : (∑ i ∈ range n, r i) ≤ ∑ i ∈ range (n+1), r i := by
      rw [sum_range_succ]
      exact le_add_of_nonneg_right (hr n (by omega))
    have z := upper (d := d) (lo n (by omega)) (hi n (by omega)) e
    rw [sum_range_succ, add_sub_cancel_left] at z
    rw [sum_range_succ, sum_range_succ]
    exact (sub_le_iff_le_add'.mp z).trans (add_le_add_left h _)

theorem allocate {n : ℕ} {d t : ℝ} {r x y : ℕ → ℝ} (hd : 0 ≤ d)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (hr : ∀ k < n, 0 ≤ r k)
    (lo : ∀ k < n, ∑ i ∈ range k, r i ≤ x k)
    (hi : ∀ k < n, ∑ i ∈ range (k+1), r i ≤ y k) :
    t * (∑ i ∈ range n, r i) ≤ t * d +
      ∑ k ∈ range n, share d (x k) (y k) * r k := by
  rw [← sub_le_iff_le_add', ← mul_sub]
  have g := sweep hd hr lo hi
  refine le_trans ?_ g
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) ht.1).trans
    (mul_le_of_le_one_left (le_max_right _ _) ht.2)

end
end N18.Interpolation.Ranked.Secant
