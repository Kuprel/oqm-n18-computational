import N18.Radial.PriceLayers

namespace N18.Interpolation.Ranked.Secant
noncomputable section
open Finset

variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]

def shares (n : ℕ) (m : I → ℝ) (p : I → ℕ → ℝ) (i : I) (k : Fin (n+1)) :=
  layer n (m i) (p i) k.val

omit [Fintype I] in
theorem shares_total (n : ℕ) (m : I → ℝ) (p : I → ℕ → ℝ) (i : I) :
    ∑ k, shares n m p i k = 1 := by
  rw [← layer_sum n (m i) (p i)]
  exact Fin.sum_univ_eq_sum_range (fun k => layer n (m i) (p i) k) _

/-- Joint price certificate. The primary labels are split across
successive prices, and the secondary labels are charged at the
secant slopes of their cumulative exposures. -/
theorem layered_cut {n : ℕ} {P : I × I → ℝ} {w : I → ℝ} (F : Kernel L P w)
    {s u m : I → ℝ} {B : I → J → ℝ} {d t : J → ℝ} {p : I → ℕ → ℝ}
    {x y : J → ℕ → ℝ} {v : Fin (n+1) → L → ℝ} {δ γ r : ℝ}
    (hp : ∀ i k, k < n → p i k ≤ p i (k+1))
    (hs : ∀ i, 0 ≤ s i) (hu : ∀ i, s i ≤ 1) (size : ∑ i, s i * w i ≤ δ)
    (hb : ∀ i j, 0 ≤ B i j) (ht : ∀ j, t j ∈ Set.Icc (0:ℝ) 1) (hd : ∀ j, 0 ≤ d j)
    (lo : ∀ j k, k < n+1 →
      ∑ l ∈ range k, flow B s (fun i => layer n (m i - γ*u i) (p i)) j l ≤ x j k)
    (hi : ∀ j k, k < n+1 →
      ∑ l ∈ range (k+1), flow B s (fun i => layer n (m i - γ*u i) (p i)) j l ≤ y j k)
    (hat : F.Feasible δ (shares n (fun i => m i - γ*u i) p) v)
    (bound : ∀ i (k : Fin (n+1)), F.price v i k + charge B d x y i k.val ≤ p i k.val)
    (hg : 0 ≤ γ) (floor : r ≤ ∑ i, s i * u i)
    (budget : (∑ i, max (p i 0-(m i-γ*u i)) 0) ≤ γ * r) :
    energy P s + (∑ j, t j * ∑ i, s i * B i j) ≤
      (∑ i, s i * m i) + ∑ j, t j * d j := by
  let cost (i : I) := m i - γ*u i
  refine cut (a := fun i => layer n (cost i) (p i)) (n := n+1)
    (fun i => layer_sum n (cost i) (p i)) (fun i k _ => layer_nonneg _ (hp i) k)
    hb hs ht hd lo hi F (b := shares n cost p)
    (fun i k => layer_nonneg _ (hp i) k.val) (shares_total n cost p)
    hu size ?_ (fun i => le_max_right _ _) hg floor budget
  intro i
  rw [← Fin.sum_univ_eq_sum_range]
  unfold Kernel.pay
  rw [← sum_add_distrib]
  have h : ∑ k : Fin (n+1), layer n (cost i) (p i) k.val * p i k.val ≤
      m i + max (p i 0 - cost i) 0 - γ*u i := by
    rw [Fin.sum_univ_eq_sum_range (fun k => layer n (cost i) (p i) k * p i k)]
    have h0 := layer_pay (cost i) (hp i)
    unfold cost at *
    linarith only [h0]
  refine le_trans ?_ h
  refine sum_le_sum fun k _ => ?_
  unfold shares
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((add_le_add (F.price_bound hat i k) le_rfl).trans (bound i k))
    (layer_nonneg _ (hp i) k.val)

end
end N18.Interpolation.Ranked.Secant
