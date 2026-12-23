import N18.Radial.MixedSweep

namespace N18.Interpolation.Ranked.Secant
noncomputable section
open Finset

theorem slope_identity {d x y : ℝ} (h : x ≤ y) :
    share d x y * (y-x) = max (y-d) 0 - max (x-d) 0 := by
  unfold share
  split
  · rename_i hx
    rw [max_eq_left (sub_nonneg.mpr (hx.trans h)), max_eq_left (sub_nonneg.mpr hx)]
    ring
  rename_i hx
  have hu : x < d := lt_of_not_ge hx
  rw [max_eq_right (sub_nonpos.mpr hu.le)]
  split
  · rename_i hy
    rw [max_eq_right (sub_nonpos.mpr hy)]
    ring
  rename_i hy
  have hv : d < y := lt_of_not_ge hy
  rw [max_eq_left (sub_nonneg.mpr hv.le), sub_zero,
    div_mul_cancel₀ _ (sub_pos.mpr (hu.trans hv)).ne']

theorem shared_edge {d x y z : ℝ} (hxy : x ≤ y) :
    share d x y ≤ share d y z := by
  rcases le_or_gt d y with h|h
  · have eq : share d y z = 1 := by simp [share,h]
    rw [eq]
    exact share_bounds.2
  have eq : share d x y = 0 := by simp [share, not_le.mpr (hxy.trans_lt h), h.le]
  rw [eq]
  exact share_bounds.1

/-- The cumulative mass before each rank. The final rank receives
all residual mass including the part above the last price. -/
def before (n : ℕ) (d : ℝ) (p : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => if i < n then share d (p i) (p (i+1)) else 1

def layer (n : ℕ) (d : ℝ) (p : ℕ → ℝ) (i : ℕ) : ℝ :=
  before n d p (i+1) - before n d p i

theorem before_bounds (n : ℕ) (d : ℝ) (p : ℕ → ℝ) (i : ℕ) :
    before n d p i ∈ Set.Icc (0:ℝ) 1 := by
  cases i with
  | zero => simp [before]
  | succ i =>
    rw [before]
    split
    · exact share_bounds
    · simp

theorem layer_nonneg {n : ℕ} {p : ℕ → ℝ} (d : ℝ)
    (hp : ∀ i < n, p i ≤ p (i+1)) (i : ℕ) :
    0 ≤ layer n d p i := by
  unfold layer
  apply sub_nonneg.mpr
  by_cases hi : i < n
  · cases i with
    | zero =>
      change 0 ≤ before n d p 1
      exact (before_bounds n d p 1).1
    | succ k =>
      rw [before, if_pos (by omega : k < n), before, if_pos hi]
      exact shared_edge (hp k (by omega))
  rw [before, if_neg hi]
  exact (before_bounds n d p i).2

theorem cumulative (n : ℕ) (d : ℝ) (p : ℕ → ℝ) (k : ℕ) :
    ∑ i ∈ range k, layer n d p i = before n d p k := by
  unfold layer
  rw [sum_range_sub, before, sub_zero]

theorem layer_sum (n : ℕ) (d : ℝ) (p : ℕ → ℝ) :
    ∑ i ∈ range (n+1), layer n d p i = 1 := by
  rw [cumulative, before, if_neg (lt_irrefl n)]

/-- The only possible excess in the expected price occurs below the
first price. Above the final price the last layer undercharges. -/
theorem layer_identity {n : ℕ} {p : ℕ → ℝ} (d : ℝ)
    (hp : ∀ i < n, p i ≤ p (i+1)) :
    ∑ i ∈ range (n+1), layer n d p i * p i =
      p n - max (p n-d) 0 + max (p 0-d) 0 := by
  have step (k : ℕ) (hk : k ≤ n) :
      ∑ i ∈ range k, layer n d p i * p i =
        before n d p k * p k - max (p k-d) 0 + max (p 0-d) 0 := by
    induction k with
    | zero => simp [before]
    | succ k ih =>
      have h : k < n := hk
      have eq := slope_identity (d := d) (hp k h)
      rw [sum_range_succ, ih h.le, layer, before, if_pos h]
      linarith only [eq]
  rw [sum_range_succ,step n le_rfl,layer,before,if_neg (lt_irrefl n)]
  ring

theorem layer_pay {n : ℕ} {p : ℕ → ℝ} (d : ℝ)
    (hp : ∀ i < n, p i ≤ p (i+1)) :
    ∑ i ∈ range (n+1), layer n d p i * p i ≤ d + max (p 0-d) 0 := by
  rw [layer_identity d hp]
  linarith only [le_max_left (p n-d) (0:ℝ)]

theorem layer_charge {n : ℕ} {p f : ℕ → ℝ} {γ d : ℝ}
    (hp : ∀ i < n, p i ≤ p (i+1)) (hf : ∀ i < n+1, f i ≤ p i) :
    ∑ i ∈ range (n+1), layer n (d-γ) p i * f i ≤
       d + max (p 0-(d-γ)) 0 - γ := by
  calc
    _ ≤ ∑ i ∈ range (n+1), layer n (d-γ) p i * p i :=
      sum_le_sum fun i hi =>
        mul_le_mul_of_nonneg_left (hf i (mem_range.mp hi)) (layer_nonneg _ hp i)
    _ ≤ _ := by linarith only [layer_pay (d-γ) hp]

end
end N18.Interpolation.Ranked.Secant
