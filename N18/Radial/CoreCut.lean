import N18.Radial.LayeredCut

namespace N18.Interpolation.Ranked.Secant
noncomputable section
open Finset

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

/-- Split the cut into a part with a separate proof and the remaining labels.
The latter also pay for all their edges to the first part. -/
theorem extend_core {P : I × I → ℝ} {B : I → J → ℝ} {m a c s : I → ℝ}
    {d b f t : J → ℝ}
    (core : energy P c + (∑ j, f j * ∑ i, c i * B i j) ≤
      (∑ i, c i * m i) + ∑ j, f j * d j)
    (tail : energy P s + (∑ j, t j * ∑ i, s i * B i j) ≤
      (∑ i, s i * a i) + ∑ j, t j * b j)
    (hi : ∀ i, 0 ≤ s i) (hj : ∀ j, 0 ≤ t j)
    (hm : ∀ i, 0 < s i → a i + exposure P c i + (∑ j, f j * B i j) ≤ m i)
    (hd : ∀ j, 0 < t j → b j + (∑ i, c i * B i j) ≤ d j) :
    energy P (fun i => c i + s i) +
      (∑ j, (f j + t j) * ∑ i, (c i + s i) * B i j) ≤
      (∑ i, (c i + s i) * m i) + ∑ j, (f j + t j) * d j := by
  have x : (∑ i, s i * (a i + exposure P c i + (∑ j, f j * B i j))) ≤
      ∑ i, s i * m i := by
    refine sum_le_sum fun i _ => ?_
    rcases (hi i).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (hm i h) h.le
  have y : (∑ j, t j * (b j + (∑ i, c i * B i j))) ≤ ∑ j, t j * d j := by
    refine sum_le_sum fun j _ => ?_
    rcases (hj j).eq_or_lt with h|h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (hd j h) h.le
  have swap : (∑ j, f j * ∑ i, s i * B i j) = ∑ i, s i * ∑ j, f j * B i j := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_left_comm _ _ _
  rw [add_selection]
  simp only [add_mul, mul_add, sum_add_distrib] at x y ⊢
  linarith only [x,y,swap,tail,core]

/-- Translate the two endpoint prices by the same initial exposure. -/
theorem share_shift (d x y q : ℝ) : share (d-q) x y = share d (q+x) (q+y) := by
  unfold share
  have h : d-q ≤ x ↔ d ≤ q+x := by constructor <;> intro a <;> linarith
  have g : y ≤ d-q ↔ q+y ≤ d := by constructor <;> intro a <;> linarith
  simp only [h, g, show y-(d-q) = q+y-d by ring,show q+y-(q+x) = y-x by ring]

/-- A positive first price is allowed once a separate argument pays for
the labels below that price. -/
theorem core_cut {n : ℕ} {P : I × I → ℝ} {w : I → ℝ} (F : Kernel L P w)
    {s c m a : I → ℝ} {B : I → J → ℝ} {d t f b : J → ℝ} {p : I → ℕ → ℝ}
    {x y : J → ℕ → ℝ} {v : Fin (n+1) → L → ℝ} {δ : ℝ}
    (core : energy P c + (∑ j, f j * ∑ i, c i * B i j) ≤
      (∑ i, c i * m i) + ∑ j, f j * d j)
    (hm : ∀ i, 0 < s i → a i + exposure P c i + (∑ j, f j * B i j) ≤ m i)
    (hd : ∀ j, 0 < t j → b j + (∑ i, c i * B i j) ≤ d j)
    (start : ∀ i, p i 0 ≤ a i)
    (hp : ∀ i k, k < n → p i k ≤ p i (k+1))
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1) (size : ∑ i, s i * w i ≤ δ)
    (hb : ∀ i j, 0 ≤ B i j) (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) (h0 : ∀ j, 0 ≤ b j)
    (lo : ∀ j k, k < n+1 →
      ∑ l ∈ range k, flow B s (fun i => layer n (a i) (p i)) j l ≤ x j k)
    (hi : ∀ j k, k < n+1 →
      ∑ l ∈ range (k+1), flow B s (fun i => layer n (a i) (p i)) j l ≤ y j k)
    (hat : F.Feasible δ (shares n a p) v)
    (bound : ∀ i (k : Fin (n+1)), F.price v i k + charge B b x y i k.val ≤ p i k.val) :
    energy P (fun i => c i + s i) +
      (∑ j, (f j + t j) * ∑ i, (c i + s i) * B i j) ≤
      (∑ i, (c i + s i) * m i) + ∑ j, (f j + t j) * d j := by
  refine extend_core core ?_ hs (fun j => (ht j).1) hm hd
  refine layered_cut (v := v) (u := fun _ => 0) (γ := 0) (r := 0)
    F hp hs hu size hb ht h0 ?_ ?_ ?_ bound le_rfl ?_ ?_
  · simpa using lo
  · simpa using hi
  · simpa using hat
  · simp
  · simp only [zero_mul, sub_zero]
    exact sum_nonpos fun i _ => max_le (sub_nonpos.mpr (start i)) le_rfl

end
end N18.Interpolation.Ranked.Secant
