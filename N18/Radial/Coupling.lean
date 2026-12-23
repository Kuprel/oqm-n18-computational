import N18.Radial.SteeredPair
import N18.Radial.Complement

namespace N18.Interpolation
noncomputable section

def weight (p : ℝ) := (p - 1/2) * (100/3)

theorem weight_bounds {p : ℝ} (h : 1/2 ≤ p) (hp : p ≤ 53/100) :
    0 ≤ weight p ∧ weight p ≤ 1 := by
  unfold weight
  constructor <;> linarith

theorem bias_eq (p : ℝ) : bias p = 3/50 * weight p := by
  unfold bias weight
  ring

/-- The incidence comparison after clearing the conditional denominator.
The first branch has bias zero. Both branches use the same steered vector. -/
def surplus (k r i₀ i₁ f₀ f₁ : ℝ) : ℝ :=
  (1-k)*(i₀-f₀) + k*i₁ - (k - (3/50)^2*k^2)*f₁ -
    r*((3/50)*k*(1-k)*(i₀-f₀+f₁) + (3/50)*k^2*i₁)

variable {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1)

/-- Here f₀ and f₁ are densities for one Alice outcome before weighting.
The factor of two converts the priors to the folded hemisphere convention. -/
theorem surplus_eq (u : Direction) (a : Bool) (i₀ i₁ f₀ f₁ : ℝ) :
    let r := (conditional h h' u a).z
    let k := weight p
    surplus k r i₀ i₁ f₀ f₁ =
      (1 - bias p*r)*(blend k i₀ i₁ -
        blend k (2*prior (1/2) u a * f₀) (2*prior (53/100) u a * f₁)) := by
  have ht := conditional_tilt h h' u a
  dsimp only at ht ⊢
  have hz := ht.1.ne'
  have lo : 2*prior (1/2) u a = 1 := by norm_num [prior, den, bias]
  have hi : 2*prior (53/100) u a = 1 + (3/50)*(sign a * u.z) := by
    unfold prior den bias
    ring
  have eq := (eq_div_iff hz).mp ht.2
  rw [lo, hi]
  unfold surplus blend
  rw [bias_eq] at eq ⊢
  linear_combination (3/50) * weight p * f₁ * eq

theorem single_gap (hp : p ≤ 53/100) (u : Direction) (a : Bool)
    (i₀ i₁ f₀ f₁ δ : ℝ) (hd : 0 ≤ δ)
    (bound : δ ≤ surplus (weight p) (conditional h h' u a).z i₀ i₁ f₀ f₁) :
    blend (weight p) (2*prior (1/2) u a * f₀) (2*prior (53/100) u a * f₁) +
      δ/(1+3/50) ≤ blend (weight p) i₀ i₁ := by
  rw [surplus_eq h h'] at bound
  have ht := (conditional_tilt h h' u a).1
  have hn : 0 ≤ bias p := by unfold bias; linarith
  have hz := mul_le_mul_of_nonneg_left (conditional h h' u a).z_bounds.1 hn
  have hc : bias p ≤ 3/50 := by unfold bias; linarith
  have hu : 1 - bias p * (conditional h h' u a).z ≤ 1 + 3/50 := by linarith only [hz,hc]
  rw [add_comm, ← le_sub_iff_add_le]
  exact (div_le_div_of_nonneg_left hd ht hu).trans ((div_le_iff₀' ht).2 bound)

/-- On the finite test alphabets it suffices to handle the remaining cuts
after removing the complement range certified by the incidence bounds. -/
theorem oneBit_of_remaining (hp : p ≤ 53/100)
    (cert : ∀ xs ys : Finset Direction, ∃ (M : Model ys) (w b : M.K → ℝ),
      (∀ j, 0 ≤ b j) ∧
      (∀ i j, M.offers (weight p) (i,j) ≤ w i * b j) ∧
      (∀ u ∈ xs, ∀ j,
        payload (M.demand h (by linarith) (53/100) (weight p) u) j + (1/160000)*b j ≤
          incidence (M.offers (weight p)) j) ∧
      ∀ u ∈ xs, ∀ A : Set M.K, 1/160000 < ∑ i, Aᶜ.indicator w i →
        trapped (M.offers (weight p)) A ≤
        ∑ k, A.indicator (payload (M.demand h (by linarith) (53/100) (weight p) u)) k) :
    OneBit p := by
  apply oneBit h hp
  intro xs ys
  obtain ⟨M,w,b,hb,hm,hg,hc⟩ := cert xs ys
  exact ⟨M, M.hall_of_remaining h (by linarith) (53/100) (weight p) xs w b (1/160000)
    hb hm hg hc⟩

end
end N18.Interpolation
