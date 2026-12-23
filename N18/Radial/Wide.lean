import N18.Radial.FineGrid

namespace N18.Interpolation.Wide
noncomputable section

def weight (p : ℝ) := (p - 1/2) * (200/7)

theorem weight_bounds {p : ℝ} (h : 1/2 ≤ p) (hp : p ≤ 107/200) :
    0 ≤ weight p ∧ weight p ≤ 1 := by
  unfold weight
  constructor <;> linarith

theorem bias_eq (p : ℝ) : bias p = 7/100 * weight p := by
  unfold bias weight
  ring

/-- The incidence comparison after clearing the conditional denominator.
The first branch has bias zero. Both branches use the same steered vector. -/
def surplus (k r i₀ i₁ f₀ f₁ : ℝ) : ℝ :=
  (1-k)*(i₀-f₀) + k*i₁ - (k - (7/100)^2*k^2)*f₁ -
    r*((7/100)*k*(1-k)*(i₀-f₀+f₁) + (7/100)*k^2*i₁)

section
variable {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1)

/-- Here f₀ and f₁ are densities for one Alice outcome before weighting.
The factor of two converts the priors to the folded hemisphere convention. -/
theorem surplus_eq (u : Direction) (a : Bool) (i₀ i₁ f₀ f₁ : ℝ) :
    let r := (conditional h h' u a).z
    let k := weight p
    surplus k r i₀ i₁ f₀ f₁ =
      (1 - bias p*r)*(blend k i₀ i₁ -
        blend k (2*prior (1/2) u a * f₀) (2*prior (107/200) u a * f₁)) := by
  have ht := conditional_tilt h h' u a
  dsimp only at ht ⊢
  have hz := ht.1.ne'
  have lo : 2*prior (1/2) u a = 1 := by norm_num [prior, den, bias]
  have hi : 2*prior (107/200) u a = 1 + (7/100)*(sign a * u.z) := by
    unfold prior den bias
    ring
  have eq := (eq_div_iff hz).mp ht.2
  rw [lo, hi]
  unfold surplus blend
  rw [bias_eq] at eq ⊢
  linear_combination (7/100) * weight p * f₁ * eq

theorem single_gap (hp : p ≤ 107/200) (u : Direction) (a : Bool)
    (i₀ i₁ f₀ f₁ δ : ℝ) (hd : 0 ≤ δ)
    (bound : δ ≤ surplus (weight p) (conditional h h' u a).z i₀ i₁ f₀ f₁) :
    blend (weight p) (2*prior (1/2) u a * f₀) (2*prior (107/200) u a * f₁) +
      δ/(1+7/100) ≤ blend (weight p) i₀ i₁ := by
  rw [surplus_eq h h'] at bound
  have ht := (conditional_tilt h h' u a).1
  have hn : 0 ≤ bias p := by unfold bias; linarith
  have hz := mul_le_mul_of_nonneg_left (conditional h h' u a).z_bounds.1 hn
  have hc : bias p ≤ 7/100 := by unfold bias; linarith
  have hu : 1 - bias p * (conditional h h' u a).z ≤ 1 + 7/100 := by linarith only [hz,hc]
  rw [add_comm, ← le_sub_iff_add_le]
  exact (div_le_div_of_nonneg_left hd ht hu).trans ((div_le_iff₀' ht).2 bound)

end

theorem oneBit {p : ℝ} (h : 1/2 ≤ p) (hp : p ≤ 107/200)
    (cuts : ∀ xs ys, ∃ M : Model ys,
      M.Hall h (by linarith) (107/200) ((p - 1/2) * (200/7)) xs) :
    OneBit p := by
  apply of_offers
  intro xs ys
  obtain ⟨M, hM⟩ := cuts xs ys
  exact M.toOffers h (by linarith) (by norm_num) (by norm_num)
    ((p - 1/2) * (200/7)) (by linarith) (by linarith) (by unfold blend; ring) hM


theorem uniform_small {p mass : ℝ} {cut : Prop} (h : 1/2 ≤ p)
    (hs : mass ≤ 1/364095500000)
    (near : 0 ≤ bias p → bias p ≤ 1/500000 → mass ≤ 1/1000000000 → cut)
    (away : mass ≤ bias p / 728191 → cut) : cut := by
  unfold bias at *
  rcases le_total (2*p-1) (1/500000) with hc | hc
  · exact near (by linarith) hc (by linarith only [hs])
  · exact away (by linarith only [hs,hc])

/-- The two small-cut estimates and the middle range need only be checked
on invariant sets. The symmetry may depend on Alice's direction. -/
theorem oneBit_of_reflected {p : ℝ} (h : 1/2 ≤ p) (hp : p ≤ 107/200)
    (cert : ∀ xs ys : Finset Direction, ∃ (M : Model ys) (w b : M.K → ℝ),
      (∀ j, 0 ≤ b j) ∧
      (∀ i j, M.offers (weight p) (i,j) ≤ w i * b j) ∧
      (∀ u ∈ xs,
        let P := M.offers (weight p)
        let m := payload (M.demand h (by linarith) (107/200) (weight p) u)
        (∀ j, m j + (1/240000)*b j ≤ incidence P j) ∧
        ∃ σ : M.K ≃ M.K, (∀ i, σ (σ i) = i) ∧ (∀ i j, P (σ i, σ j) = P (i,j)) ∧
          (∀ i, m (σ i) = m i) ∧
          ∀ A : Set M.K, σ ⁻¹' A = A → 1/240000 < ∑ i, Aᶜ.indicator w i →
            let mass := ∑ i, A.indicator w i
            (0 ≤ bias p → bias p ≤ 1/500000 → mass ≤ 1/1000000000 → 0 ≤ slack P m A) ∧
            (mass ≤ bias p / 728191 → 0 ≤ slack P m A) ∧
            (1/364095500000 < mass → 0 ≤ slack P m A))) :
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
  rcases le_or_gt (∑ i, Bᶜ.indicator w i) (1/240000) with hs | hs
  · apply sub_nonneg.mpr
    apply near_full _ _ _ _ _ _ hb hm hg B hs
    rw [payload_sum, M.demand_one]
    unfold Model.offers
    rw [sum_blend, M.pair_one, M.pair_one]
    unfold blend
    ring
  · obtain ⟨hl,hr,hmid⟩ := hsets B hB hs
    rcases le_or_gt (∑ i, B.indicator w i) (1/364095500000) with hl' | hl'
    · exact uniform_small h hl' hl hr
    · exact hmid hl'

#print axioms oneBit_of_reflected
end
end N18.Interpolation.Wide
