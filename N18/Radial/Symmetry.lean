import N18.Radial.Small

namespace N18.Interpolation
noncomputable section

variable {K : Type} [Fintype K]

def slack (P : K × K → ℝ) (m : K → ℝ) (A : Set K) : ℝ :=
  (∑ i, A.indicator m i) - trapped P A

theorem slack_submodular {P : K × K → ℝ} (hp : ∀ x, 0 ≤ P x)
    (m : K → ℝ) (A B : Set K) :
    slack P m (A ∩ B) + slack P m (A ∪ B) ≤ slack P m A + slack P m B := by
  have hsum : (∑ i, (A ∩ B).indicator m i) + ∑ i, (A ∪ B).indicator m i =
      (∑ i, A.indicator m i) + ∑ i, B.indicator m i := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ha,hb]
  have hpair : trapped P A + trapped P B ≤ trapped P (A ∩ B) + trapped P (A ∪ B) := by
    unfold trapped
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases ha : x.1 ∈ A <;> by_cases hb : x.1 ∈ B <;>
      by_cases hc : x.2 ∈ A <;> by_cases hd : x.2 ∈ B <;>
      simp [Set.indicator, ha, hb, hc, hd, hp x]
  unfold slack
  linarith only [hsum,hpair]

theorem slack_preimage {P : K × K → ℝ} {m : K → ℝ} (σ : K ≃ K)
    (hp : ∀ i j, P (σ i, σ j) = P (i,j)) (hm : ∀ i, m (σ i) = m i) (A : Set K) :
    slack P m (σ ⁻¹' A) = slack P m A := by
  unfold slack trapped
  congr 1
  · refine Fintype.sum_equiv σ _ _ fun i => ?_
    simp [Set.indicator,hm]
    rfl
  · refine Fintype.sum_equiv (Equiv.prodCongr σ σ) _ _ fun x => ?_
    rcases x with ⟨i,j⟩
    simp [Set.indicator,hp]
    rfl

/-- A reflected pair and its union and intersection have the same total weight. -/
theorem reflected_size (σ : K ≃ K) (w : K → ℝ) (hw : ∀ i, w (σ i) = w i) (A : Set K) :
    (∑ i, (A ∩ σ ⁻¹' A).indicator w i) + ∑ i, (A ∪ σ ⁻¹' A).indicator w i =
      2 * ∑ i, A.indicator w i := by
  have h : ∑ i, (σ ⁻¹' A).indicator w i = ∑ i, A.indicator w i := by
    refine Fintype.sum_equiv σ _ _ fun i => ?_
    simp [Set.indicator,hw]
    rfl
  rw [two_mul]
  conv_rhs => rhs; rw [← h]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases ha : i ∈ A <;> by_cases hb : σ i ∈ A <;> simp [ha,hb]

/-- With a common reflection symmetry, a violation can always be found among
invariant cuts. No symmetry of the individual response rules is required. -/
theorem of_reflected_cuts {P : K × K → ℝ} {m : K → ℝ} (hn : ∀ x, 0 ≤ P x)
    (σ : K ≃ K) (hσ : ∀ i, σ (σ i) = i)
    (hp : ∀ i j, P (σ i, σ j) = P (i,j)) (hm : ∀ i, m (σ i) = m i)
    (hs : ∀ A : Set K, σ ⁻¹' A = A → 0 ≤ slack P m A) (A : Set K) :
    trapped P A ≤ ∑ i, A.indicator m i := by
  have hi : σ ⁻¹' (A ∩ σ ⁻¹' A) = A ∩ σ ⁻¹' A := by
    ext i
    simp [hσ,and_comm]
  have hu : σ ⁻¹' (A ∪ σ ⁻¹' A) = A ∪ σ ⁻¹' A := by
    ext i
    simp [hσ,or_comm]
  have h := slack_submodular hn m A (σ ⁻¹' A)
  rw [slack_preimage σ hp hm] at h
  have hA : 0 ≤ slack P m A := by linarith only [h, hs _ hi, hs _ hu]
  exact sub_nonneg.mp hA

theorem uniform_small {p mass : ℝ} {cut : Prop} (h : 1/2 ≤ p)
    (hs : mass ≤ 1/346056000000)
    (near : 0 ≤ bias p → bias p ≤ 1/500000 → mass ≤ 1/1000000000 → cut)
    (away : mass ≤ bias p / 692112 → cut) : cut := by
  unfold bias at *
  rcases le_total (2*p-1) (1/500000) with hc | hc
  · exact near (by linarith) hc (by linarith only [hs])
  · exact away (by linarith only [hs,hc])

/-- The two small-cut estimates and the middle range need only be checked
on invariant sets. The symmetry may depend on Alice's direction. -/
theorem oneBit_of_reflected {p : ℝ} (h : 1/2 ≤ p) (hp : p ≤ 53/100)
    (cert : ∀ xs ys : Finset Direction, ∃ (M : Model ys) (w b : M.K → ℝ),
      (∀ j, 0 ≤ b j) ∧
      (∀ i j, M.offers (weight p) (i,j) ≤ w i * b j) ∧
      (∀ u ∈ xs,
        let P := M.offers (weight p)
        let m := payload (M.demand h (by linarith) (53/100) (weight p) u)
        (∀ j, m j + (1/160000)*b j ≤ incidence P j) ∧
        ∃ σ : M.K ≃ M.K, (∀ i, σ (σ i) = i) ∧ (∀ i j, P (σ i, σ j) = P (i,j)) ∧
          (∀ i, m (σ i) = m i) ∧
          ∀ A : Set M.K, σ ⁻¹' A = A → 1/160000 < ∑ i, Aᶜ.indicator w i →
            let mass := ∑ i, A.indicator w i
            (0 ≤ bias p → bias p ≤ 1/500000 → mass ≤ 1/1000000000 → 0 ≤ slack P m A) ∧
            (mass ≤ bias p / 692112 → 0 ≤ slack P m A) ∧
            (1/346056000000 < mass → 0 ≤ slack P m A))) :
    OneBit p := by
  apply oneBit h hp
  intro xs ys
  obtain ⟨M,w,b,hb,hm,hc⟩ := cert xs ys
  refine ⟨M, ?_⟩
  intro u hu A
  rw [payload_set]
  obtain ⟨hg,σ,hinv,hP,hd,hsets⟩ := hc u hu
  obtain ⟨ht,ht'⟩ := weight_bounds h hp
  refine of_reflected_cuts (fun k => blend_nonneg ht ht'
    (M.pair_nonneg false k) (M.pair_nonneg true k)) σ hinv hP hd ?_ A
  intro B hB
  rcases le_or_gt (∑ i, Bᶜ.indicator w i) (1/160000) with hs | hs
  · apply sub_nonneg.mpr
    apply near_full _ _ _ _ _ _ hb hm hg B hs
    rw [payload_sum, M.demand_one]
    unfold Model.offers
    rw [sum_blend, M.pair_one, M.pair_one]
    unfold blend
    ring
  · obtain ⟨hl,hr,hmid⟩ := hsets B hB hs
    rcases le_or_gt (∑ i, B.indicator w i) (1/346056000000) with hl' | hl'
    · exact uniform_small h hl' hl hr
    · exact hmid hl'

end
end N18.Interpolation
