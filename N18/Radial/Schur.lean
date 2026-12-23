import N18.Radial.CoreCut

namespace N18.Interpolation.Schur
noncomputable section
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

/-- A strictly positive supersolution bounds every subsolution of the
same increasing, subhomogeneous price estimate. -/
theorem compare {p v : I → ℝ} {T : (I → ℝ) → I → ℝ}
    (hp : ∀ i, 0 < p i) (upper : ∀ i, T p i < p i)
    (lower : ∀ i, v i ≤ T v i)
    (scale : ∀ a : ℝ, 1 ≤ a → (∀ i, v i ≤ a * p i) →
      ∀ i, T v i ≤ a * T p i) :
    ∀ i, v i ≤ p i := by
  intro i
  by_contra! h
  let : Nonempty I := ⟨i⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun k => v k / p k) univ_nonempty
  let a := v j / p j
  have hs (k : I) : v k ≤ a * p k := (div_le_iff₀ (hp k)).mp (hj k (mem_univ _))
  have ha : 1 ≤ a := (one_le_div (hp i)).mpr h.le |>.trans (hj i (mem_univ _))
  have hh := (lower j).trans (scale a ha hs j)
  have ht : v j < a * p j :=
    lt_of_le_of_lt hh (mul_lt_mul_of_pos_left (upper j) (lt_of_lt_of_le zero_lt_one ha))
  rw [show a * p j = v j from div_mul_cancel₀ _ (hp j).ne'] at ht
  exact lt_irrefl _ ht

private theorem normalize {x w p c : ℝ} (hw : 0 ≤ w) (hp : 0 < p)
    (hc : 0 ≤ c) (hx : x^2 ≤ w*c) :
    ∃ t : ℝ, x = w*p*t ∧ w*p^2*t^2 ≤ c := by
  rcases hw.eq_or_lt with hw|hw
  · subst w
    exact ⟨0, by nlinarith [sq_nonneg x], by simpa using hc⟩
  let t := x / (w*p)
  have ht : x = w*p*t := (mul_div_cancel₀ _ (mul_pos hw hp).ne').symm
  refine ⟨t,ht,(mul_le_mul_iff_right₀ hw).mp ?_⟩
  calc
    w * (w * p^2 * t^2) = (w*p*t)^2 := by ring
    _ = x^2 := by rw [← ht]
    _ ≤ _ := hx

/-- The weighted Schur bound, including bins with zero weight.
Only the row inequalities for a single positive vector are needed. -/
theorem weighted {K : I → I → ℝ} {x w p c : I → ℝ}
    (hn : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hp : ∀ i, 0 < p i) (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, 0 ≤ c i)
    (hx : ∀ i, x i ^ 2 ≤ w i * c i)
    (row : ∀ i, (∑ j, K i j * (w j * p j)) ≤ p i) :
    (∑ i, ∑ j, K i j * x i * x j) ≤ ∑ i, c i := by
  choose t ht ht' using fun i => normalize (hw i) (hp i) (hc i) (hx i)
  let R (i j : I) := (w i * p i * t i ^ 2) * (K i j * (w j * p j))
  have hr : (∑ i, ∑ j, R i j) ≤ ∑ i, c i := by
    refine sum_le_sum fun i _ => ?_
    unfold R
    rw [← mul_sum]
    apply le_trans (mul_le_mul_of_nonneg_left (row i)
      (mul_nonneg (mul_nonneg (hw i) (hp i).le) (sq_nonneg _)))
    rw [show w i * p i * t i ^ 2 * p i = w i * p i ^ 2 * t i ^ 2 by ring]
    exact ht' i
  have pair (i j : I) : 2 * (K i j * x i * x j) ≤ R i j + R j i := by
    have h := mul_nonneg (mul_nonneg (hn i j)
      (mul_nonneg (mul_nonneg (hw i) (hp i).le) (mul_nonneg (hw j) (hp j).le)))
      (sq_nonneg (t i - t j))
    dsimp [R]
    rw [hs j i, ht i, ht j]
    linarith only [h]
  have bound := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair i j
  simp only [sum_add_distrib, ← mul_sum] at bound
  have flip : (∑ i, ∑ j, R j i) = (∑ i, ∑ j, R i j) := sum_comm
  linarith only [hr, flip, bound]

def effective (A : I → I → ℝ) (B : I → J → ℝ) (z : J → ℝ) (i k : I) : ℝ :=
  A i k + ∑ j, B i j * z j * B k j

omit [Fintype I] in
theorem effective_symm {A : I → I → ℝ} (B : I → J → ℝ) (z : J → ℝ)
    (hs : ∀ i k, A i k = A k i) (i k : I) :
    effective A B z i k = effective A B z k i := by
  unfold effective
  rw [hs i k]
  exact congrArg _ (sum_congr rfl fun j _ => by ring)

theorem effective_row (A : I → I → ℝ) (B : I → J → ℝ) (z : J → ℝ)
    (x : I → ℝ) (i : I) :
    (∑ k, effective A B z i k * x k) =
      (∑ k, A i k * x k) + ∑ j, B i j * z j * ∑ k, B k j * x k := by
  simp only [effective, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  congr 1
  rw [sum_comm]

theorem effective_energy (A : I → I → ℝ) (B : I → J → ℝ) (z : J → ℝ)
    (x : I → ℝ) :
    (∑ i, ∑ k, effective A B z i k * x i * x k) =
      (∑ i, ∑ k, A i k * x i * x k) +
        ∑ j, z j * (∑ i, B i j * x i)^2 := by
  have row (i : I) :
      (∑ k, effective A B z i k * x i * x k) =
        (∑ k, A i k * x i * x k) +
        ∑ j, z j * (∑ k, B k j * x k) * (B i j * x i) := by
    simp_rw [mul_right_comm _ (x i) (x _)]
    rw [← sum_mul, effective_row, add_mul, sum_mul, sum_mul]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  simp_rw [row]
  rw [sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum]
  ring

/-- Eliminate the secondary labels at their exposure prices, and
bound the resulting quadratic form by the cost on the first labels. -/
theorem mixed {A : I → I → ℝ} {B : I → J → ℝ}
    {w p x f : I → ℝ} {z q y g : J → ℝ}
    (ha : ∀ i k, 0 ≤ A i k) (hs : ∀ i k, A i k = A k i)
    (hb : ∀ i j, 0 ≤ B i j) (hp : ∀ i, 0 < p i)
    (hw : ∀ i, 0 ≤ w i) (hz : ∀ j, 0 ≤ z j)
    (row : ∀ i, (∑ k, A i k * (w k * p k)) + (∑ j, B i j * z j * q j) ≤ p i)
    (col : ∀ j, (∑ i, B i j * (w i * p i)) ≤ q j)
    (hf : ∀ i, 0 ≤ f i) (cost : ∀ i, (x i)^2 ≤ w i * (2 * f i))
    (gain : ∀ j, 2 * (y j * (∑ i, B i j * x i) - g j) ≤
      z j * (∑ i, B i j * x i)^2) :
    (∑ i, ∑ k, A i k * x i * x k) / 2 +
      (∑ j, y j * (∑ i, B i j * x i)) ≤ (∑ i, f i) + ∑ j, g j := by
  have hrow (i : I) : ∑ k, effective A B z i k * (w k * p k) ≤ p i := by
    rw [effective_row A B z (fun k => w k * p k)]
    apply le_trans _ (row i)
    exact add_le_add le_rfl (sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (col j) (mul_nonneg (hb i j) (hz j)))
  have nn (i k : I) : 0 ≤ effective A B z i k :=
    add_nonneg (ha i k) (sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hb i j) (hz j)) (hb k j))
  have main := weighted nn (effective_symm B z hs) hp hw
    (fun i => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (hf i)) cost hrow
  rw [effective_energy, ← mul_sum] at main
  have aux := sum_le_sum (s := univ) fun j _ => gain j
  rw [← mul_sum, sum_sub_distrib] at aux
  linarith only [main,aux]

end
end N18.Interpolation.Schur
