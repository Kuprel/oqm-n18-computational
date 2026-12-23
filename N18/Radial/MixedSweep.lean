import N18.Radial.Secant

namespace N18.Interpolation.Ranked.Secant
noncomputable section
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- Mixed pairs have their first endpoint in I and second endpoint in J.
The layers of each first endpoint can have arbitrary nonnegative mass. -/
def flow (B : I → J → ℝ) (s : I → ℝ) (a : I → ℕ → ℝ) (j : J) (k : ℕ) :=
  ∑ i, s i * a i k * B i j

def charge (B : I → J → ℝ) (d : J → ℝ) (x y : J → ℕ → ℝ) (i : I) (k : ℕ) :=
  ∑ j, share (d j) (x j k) (y j k) * B i j

omit [Fintype J] in
theorem total {n : ℕ} {a : I → ℕ → ℝ} (ha : ∀ i, ∑ k ∈ range n, a i k = 1)
    (B : I → J → ℝ) (s : I → ℝ) (j : J) :
    ∑ k ∈ range n, flow B s a j k = ∑ i, s i * B i j := by
  unfold flow
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_mul, ← mul_sum, ha i,mul_one]

theorem charge_sum (n : ℕ) (a : I → ℕ → ℝ) (B : I → J → ℝ) (s : I → ℝ)
    (d : J → ℝ) (x y : J → ℕ → ℝ) :
    (∑ j, ∑ k ∈ range n, share (d j) (x j k) (y j k) * flow B s a j k) =
      ∑ i, s i * ∑ k ∈ range n, a i k * charge B d x y i k := by
  unfold charge flow
  simp only [mul_sum]
  rw [sum_comm, sum_comm (s := (univ : Finset I))]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- No rank assignment is required for the second labels. Only upper
bounds on the mass offered before and after each layer are used. -/
theorem mixed {n : ℕ} {a : I → ℕ → ℝ} {B : I → J → ℝ} {s : I → ℝ}
    {d t : J → ℝ} {x y : J → ℕ → ℝ}
    (ha : ∀ i, ∑ k ∈ range n, a i k = 1)
    (hp : ∀ i k, k < n → 0 ≤ a i k) (hb : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) (hd : ∀ j, 0 ≤ d j)
    (lo : ∀ j k, k < n → ∑ l ∈ range k, flow B s a j l ≤ x j k)
    (hi : ∀ j k, k < n → ∑ l ∈ range (k+1), flow B s a j l ≤ y j k) :
    (∑ j, t j * ∑ i, s i * B i j) ≤ (∑ j, t j * d j) +
      ∑ i, s i * ∑ k ∈ range n, a i k * charge B d x y i k := by
  rw [← charge_sum, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← total ha B s j]
  exact allocate (hd j) (ht j) (fun k hk =>
    sum_nonneg fun i _ => mul_nonneg (mul_nonneg (hs i) (hp i k hk)) (hb i j))
      (lo j) (hi j)

/-- Combine an arbitrary rank allocation on the first labels with the
incremental bill for mixed pairs. The mass used to pay for rounding
errors can differ from the weight used to cap the pair prices. -/
theorem cut {n : ℕ} {a : I → ℕ → ℝ} {B : I → J → ℝ} {s : I → ℝ}
    {d t : J → ℝ} {x y : J → ℕ → ℝ}
    (ha : ∀ i, ∑ k ∈ range n, a i k = 1)
    (hp : ∀ i k, k < n → 0 ≤ a i k) (hb : ∀ i j, 0 ≤ B i j)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) (hd : ∀ j, 0 ≤ d j)
    (lo : ∀ j k, k < n → ∑ l ∈ range k, flow B s a j l ≤ x j k)
    (hi : ∀ j k, k < n → ∑ l ∈ range (k+1), flow B s a j l ≤ y j k)
    {L R : Type} [Fintype L] [Fintype R] [LinearOrder R]
    {P : I × I → ℝ} {w m e u : I → ℝ} {δ γ r : ℝ}
    (F : Kernel L P w) {b : I → R → ℝ}
    (hpos : ∀ i k, 0 ≤ b i k) (unit : ∀ i, ∑ k, b i k = 1)
    (hu : ∀ i, s i ≤ 1) (size : ∑ i, s i * w i ≤ δ)
    (price : ∀ i, F.pay δ b i + (∑ k ∈ range n, a i k * charge B d x y i k) ≤
      m i + e i - γ * u i)
    (he : ∀ i, 0 ≤ e i) (hg : 0 ≤ γ) (floor : r ≤ ∑ i, s i * u i)
    (budget : ∑ i, e i ≤ γ * r) :
    energy P s + (∑ j, t j * ∑ i, s i * B i j) ≤
      (∑ i, s i * m i) + ∑ j, t j * d j := by
  have h := mixed ha hp hb hs ht hd lo hi
  have left : energy P s ≤ ∑ i, s i * F.pay δ b i :=
    F.fractional hpos unit (fun _ => le_rfl) hs hu size
  have paid : ∑ i, s i * e i ≤ γ * ∑ i, s i * u i :=
    (sum_le_sum fun i _ => mul_le_of_le_one_left (he i) (hu i)).trans
      (budget.trans (mul_le_mul_of_nonneg_left floor hg))
  have both := sum_le_sum (s := (univ : Finset I))
    (fun i _ => mul_le_mul_of_nonneg_left (price i) (hs i))
  simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib] at both
  have eq : (∑ i, s i * (γ * u i)) = γ * ∑ i, s i * u i := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [eq] at both
  linarith only [left, h, paid, both]

end
end N18.Interpolation.Ranked.Secant
