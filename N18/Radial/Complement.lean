import N18.Radial.Interpolation
import N18.CrossCuts

namespace N18.Interpolation
noncomputable section

variable {K : Type} [Fintype K]

def incidence (P : K × K → ℝ) (k : K) : ℝ := ∑ i, (P (k,i) + P (i,k))

theorem incidence_sum (P : K × K → ℝ) (B : Set K) :
    ∑ k, B.indicator (incidence P) k =
      ∑ i, ∑ j, (B.indicator (fun k => P (k,j)) i + B.indicator (fun k => P (i,k)) j) := by
  simp only [Finset.sum_add_distrib]
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : k ∈ B <;> simp [h, incidence, Finset.sum_add_distrib]

theorem complement_identity (P : K × K → ℝ) (A : Set K) :
    trapped P A + ∑ k, Aᶜ.indicator (incidence P) k =
    (∑ i, P i) + trapped P Aᶜ := by
  rw [incidence_sum]
  simp only [trapped, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : i ∈ A <;> by_cases hj : j ∈ A <;> simp [hi,hj,Set.indicator]

/-- Bound both offers landing in the complement by charging the pair
to its second endpoint. The weight of the first label can vanish. -/
theorem near_full (P : K × K → ℝ) (m w b : K → ℝ) (radius : ℝ)
    (tot : ∑ i, P i = ∑ k, m k) (hb : ∀ j, 0 ≤ b j)
    (pair : ∀ i j, P (i,j) ≤ w i * b j)
    (gap : ∀ j, m j + radius * b j ≤ incidence P j)
    (A : Set K) (size : ∑ i, Aᶜ.indicator w i ≤ radius) :
    trapped P A ≤ ∑ k, A.indicator m k := by
  have cost : (∑ k, Aᶜ.indicator m k) + trapped P Aᶜ ≤
      ∑ k, Aᶜ.indicator (incidence P) k := by
    unfold trapped
    rw [Fintype.sum_prod_type, Finset.sum_comm (f := fun i j =>
      {k : K × K | k.1 ∈ Aᶜ ∧ k.2 ∈ Aᶜ}.indicator P (i,j)), ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases hj : j ∈ Aᶜ
    · rw [Set.indicator_of_mem hj, Set.indicator_of_mem hj]
      apply le_trans _ (gap j)
      apply add_le_add le_rfl
      apply le_trans _ (mul_le_mul_of_nonneg_right size (hb j))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ Aᶜ
      · rw [Set.indicator_of_mem (show (i,j) ∈ {k : K × K | k.1 ∈ Aᶜ ∧ k.2 ∈ Aᶜ}
            from ⟨hi,hj⟩), Set.indicator_of_mem hi]
        exact pair i j
      · rw [Set.indicator_of_notMem (show (i,j) ∉ {k : K × K | k.1 ∈ Aᶜ ∧ k.2 ∈ Aᶜ}
            from fun h => hi h.1), Set.indicator_of_notMem hi, zero_mul]
    · have h : j ∈ A := by simpa using hj
      simp [Set.indicator,h]
  have partition : (∑ k, A.indicator m k) + ∑ k, Aᶜ.indicator m k = ∑ k, m k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : k ∈ A <;> simp [h]
  linarith only [complement_identity P A, partition, cost, tot]

namespace Model

variable {p : ℝ} {ys : Finset Direction} (M : Model ys)
  (h : 1/2 ≤ p) (h' : p < 1)

theorem hall_of_remaining (r t : ℝ) (xs : Finset Direction) (w b : M.K → ℝ)
    (radius : ℝ) (hb : ∀ j, 0 ≤ b j)
    (pair : ∀ i j, M.offers t (i,j) ≤ w i * b j)
    (gap : ∀ u ∈ xs, ∀ j,
      payload (M.demand h h' r t u) j + radius * b j ≤ incidence (M.offers t) j)
    (remaining : ∀ u ∈ xs, ∀ A : Set M.K, radius < ∑ i, Aᶜ.indicator w i →
      trapped (M.offers t) A ≤ ∑ k, A.indicator (payload (M.demand h h' r t u)) k) :
    M.Hall h h' r t xs := by
  intro u hu A
  rw [payload_set]
  rcases le_or_gt (∑ i, Aᶜ.indicator w i) radius with hs | hs
  · apply near_full _ _ _ _ _ _ hb pair (gap u hu) A hs
    rw [payload_sum, M.demand_one]
    unfold offers
    rw [sum_blend, M.pair_one, M.pair_one]
    unfold blend
    ring
  · exact remaining u hu A hs

end Model
end
end N18.Interpolation
