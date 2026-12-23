import N18.Radial.SchurFeatures

namespace N18.Interpolation.LabelLaw.Ball
open MeasureTheory
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur 


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {A : Set X}
  {I : Type} [Fintype I]

/-- A family of upper bounds for the surplus controls the squared mass of
every selection. It suffices to test prices up to the maximum mass divided
by the proposed weight. -/
theorem support_square {f g : X → ℝ} {r c : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hn : 0 ≤ ∫ x in A, f x ∂μ)
    (hr : 0 < r) (hc : (∫ x in A, f x ∂μ) ≤ c)
    (hat : ∀ a : ℝ, 0 ≤ a → a*r ≤ c →
      2*(∫ x, max 0 (a*f x - g x) ∂μ) ≤ r*a^2) :
    (∫ x in A, f x ∂μ)^2 ≤ r*(2*∫ x in A, g x ∂μ) := by
  let a := (∫ x in A, f x ∂μ)/r
  have ha : 0 ≤ a := div_nonneg hn hr.le
  have he : a*r = ∫ x in A, f x ∂μ := div_mul_cancel₀ _ hr.ne'
  have hi : Integrable (fun x => a*f x - g x) μ := (hf.const_mul _).sub hg
  have hj : Integrable (fun x => max 0 (a*f x - g x)) μ :=
    (integrable_zero _ _ _).sup hi
  have h := (integral_mono (μ := μ.restrict A) hi.integrableOn hj.integrableOn
      (fun _ => le_max_right _ _)).trans
    (setIntegral_le_integral hj (ae_of_all _ fun _ => le_max_left _ _))
  rw [integral_sub (hf.const_mul _).integrableOn hg.integrableOn,integral_const_mul] at h
  have hb := hat a ha (he.trans_le hc)
  rw [← he] at h ⊢
  linarith only [mul_le_mul_of_nonneg_right h hr.le, mul_le_mul_of_nonneg_right hb hr.le]

/-- A Schur estimate with one independent surplus bound per feature. The
charge allocated to each feature may depend measurably on the site. -/
theorem support_cut {K : I → I → ℝ} {f g : I → X → ℝ} {d : X → ℝ}
    {p r c : I → ℝ}
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hp : ∀ i, 0 < p i) (hr : ∀ i, 0 < r i)
    (row : ∀ i, (∑ j, K i j * r j) ≤ p i)
    (hf : ∀ i, Integrable (f i) μ) (hg : ∀ i, Integrable (g i) μ)
    (hd : Integrable d μ)
    (hn : ∀ i, 0 ≤ ∫ x in A, f i x ∂μ)
    (hc : ∀ i, (∫ x in A, f i x ∂μ) ≤ c i)
    (pay : ∀ᵐ x ∂μ.restrict A, (∑ i, p i * g i x) ≤ d x)
    (hat : ∀ i (a : ℝ), 0 ≤ a → a*r i ≤ c i →
      2*(∫ x, max 0 (a*f i x - g i x) ∂μ) ≤ r i*a^2) :
    (∑ i, ∑ j, K i j * (∫ x in A, f i x ∂μ) * (∫ x in A, f j x ∂μ)) ≤
      2*∫ x in A, d x ∂μ := by
  let m (i : I) := ∫ x in A, g i x ∂μ
  have hsq (i : I) : (∫ x in A, f i x ∂μ)^2 ≤ r i*(2*m i) :=
    support_square (hf i) (hg i) (hn i) (hr i) (hc i) (hat i)
  have hn' (i : I) : 0 ≤ 2*m i :=
    nonneg_of_mul_nonneg_right ((sq_nonneg _).trans (hsq i)) (hr i)
  have hrow (i : I) : (∑ j, K i j * ((r j / p j) * p j)) ≤ p i := by
    simp_rw [div_mul_cancel₀ _ (hp _).ne']; exact row i
  have hsq' (i : I) : (∫ x in A, f i x ∂μ)^2 ≤ (r i/p i)*(p i*(2*m i)) := by
    rw [← mul_assoc,div_mul_cancel₀ _ (hp i).ne']
    exact hsq i
  refine (weighted hk hs hp (fun i => div_nonneg (hr i).le (hp i).le)
    (fun i => mul_nonneg (hp i).le (hn' i)) hsq' hrow).trans ?_
  have hi (i : I) (_ : i ∈ (univ : Finset I)) :
      Integrable (fun x => p i * g i x) (μ.restrict A) :=
    ((hg i).const_mul (p i)).integrableOn
  have h := integral_mono_ae (integrable_finsetSum _ hi) hd.integrableOn pay
  rw [integral_finsetSum _ hi] at h
  simp only [integral_const_mul] at h
  rw [show (∑ i, p i*(2*m i)) = 2*(∑ i, p i*m i) by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_left_comm _ _ _]
  exact mul_le_mul_of_nonneg_left h (by norm_num)


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
