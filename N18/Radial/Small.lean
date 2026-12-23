import N18.Radial.Coupling

namespace N18.Interpolation
noncomputable section

variable {K : Type} [Fintype K]

/-- Bound first-label cuts by two separable charges and a nonnegative
remainder. The second charge can pay for the mixed pairs on which the
second label has appreciable demand. -/
structure Small (P : K × K → ℝ) (m w : K → ℝ) (δ : ℝ) where
  remainder : K × K → ℝ
  left : K → ℝ
  right : K → ℝ
  nonneg : ∀ i j, 0 ≤ remainder (i,j)
  left_nonneg : ∀ i, 0 ≤ left i
  right_nonneg : ∀ j, 0 ≤ right j
  pair : ∀ i j, P (i,j) ≤ remainder (i,j) + left i*w j + w i*right j
  budget : ∀ i, (∑ j, remainder (i,j)) + left i*δ + δ*right i ≤ m i

theorem small_cut {P : K × K → ℝ} {m w : K → ℝ} {δ : ℝ}
    (C : Small P m w δ) (A : Set K) (hs : ∑ i, A.indicator w i ≤ δ) :
    trapped P A ≤ ∑ i, A.indicator m i := by
  classical
  let S := Finset.univ.filter (· ∈ A)
  have sum_eq (f : K → ℝ) : ∑ i, A.indicator f i = ∑ i ∈ S, f i := by
    simp only [Set.indicator, S, Finset.sum_filter]
  have trap : trapped P A = ∑ i ∈ S, ∑ j ∈ S, P (i,j) := by
    simp only [trapped, Fintype.sum_prod_type, Set.indicator, Set.mem_ofPred_eq, S,
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A <;> simp [hi]
  rw [sum_eq] at hs
  rw [trap, sum_eq]
  have hc (i : K) : (∑ j ∈ S, C.remainder (i,j)) ≤ ∑ j, C.remainder (i,j) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => C.nonneg i j
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (C.remainder (i,j) + C.left i*w j + w i*C.right j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => C.pair i j
    _ = ∑ i ∈ S, ((∑ j ∈ S, C.remainder (i,j)) +
        C.left i*(∑ j ∈ S, w j) + (∑ j ∈ S, w j)*C.right i) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i _ => le_trans ?_ (C.budget i)
      exact add_le_add (add_le_add (hc i) (mul_le_mul_of_nonneg_left hs (C.left_nonneg i)))
        (mul_le_mul_of_nonneg_right hs (C.right_nonneg i))

/-- A discrete model with both end ranges certified only needs
the remaining interval of first-label masses. -/
theorem oneBit_of_middle {p : ℝ} (h : 1/2 ≤ p) (hp : p ≤ 53/100) (δ : ℝ)
    (cert : ∀ xs ys : Finset Direction, ∃ (M : Model ys) (w b : M.K → ℝ),
      (∀ j, 0 ≤ b j) ∧
      (∀ i j, M.offers (weight p) (i,j) ≤ w i * b j) ∧
      (∀ u ∈ xs, ∀ j,
        payload (M.demand h (by linarith) (53/100) (weight p) u) j + (1/160000)*b j ≤
          incidence (M.offers (weight p)) j) ∧
      (∀ u ∈ xs, Nonempty (Small (M.offers (weight p))
        (payload (M.demand h (by linarith) (53/100) (weight p) u)) w δ)) ∧
      ∀ u ∈ xs, ∀ A : Set M.K, 1/160000 < ∑ i, Aᶜ.indicator w i →
        δ < ∑ i, A.indicator w i →
        trapped (M.offers (weight p)) A ≤
        ∑ k, A.indicator (payload (M.demand h (by linarith) (53/100) (weight p) u)) k) :
    OneBit p := by
  apply oneBit_of_remaining h (by linarith) hp
  intro xs ys
  obtain ⟨M,w,b,hb,hm,hg,hs,hc⟩ := cert xs ys
  refine ⟨M,w,b,hb,hm,hg,?_⟩
  intro u hu A ha
  rcases le_or_gt (∑ i, A.indicator w i) δ with hsize | hsize
  · obtain ⟨C⟩ := hs u hu
    exact small_cut C A hsize
  · exact hc u hu A ha hsize

end
end N18.Interpolation
