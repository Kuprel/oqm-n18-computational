import N18.Radial.LabelDensity

namespace N18.Interpolation.LabelLaw
open MeasureTheory Set
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

theorem sign_integrable {m : X → ℝ} (hm : Integrable m μ) {b : X → Bool}
    (hb : Measurable b) : Integrable (fun x => m x * sign (b x)) μ := by
  have e : (fun x => m x * sign (b x)) =
      ({x | b x = true}.indicator m - {x | b x = false}.indicator m) := by
    funext x
    cases h : b x <;> simp [Pi.sub_apply,Set.indicator,h,sign]
  rw [e]
  exact (hm.indicator (hb (measurableSet_singleton true))).sub
    (hm.indicator (hb (measurableSet_singleton false)))

theorem mass_of_sign {m : X → ℝ} (hm : Integrable m μ) {b : X → Bool}
    (hb : Measurable b) (k : Bool) :
    (∫ x in {x | b x = k}, m x ∂μ) =
      ((∫ x, m x ∂μ) + sign k*(∫ x, m x*sign (b x) ∂μ))/2 := by
  have hs : MeasurableSet {x | b x = k} := hb (measurableSet_singleton k)
  have e : {x | b x = k}.indicator m =
      (fun x => (m x + sign k*(m x*sign (b x)))/2) := by
    funext x
    cases k <;> cases h : b x <;> simp [Set.indicator,h,sign]
  rw [← integral_indicator hs,e,integral_div,
    integral_add hm ((sign_integrable hm hb).const_mul _),integral_const_mul]

theorem of_moments {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1) {ν : Measure (X × X)}
    (J : X × X → ℝ) (m : Direction → Bool → X → ℝ) (reply : X → Direction → Bool)
    (hJ : Integrable J ν) (hJ' : 0 ≤ᵐ[ν] J) (total : ∫ x, J x ∂ν = 1)
    (hm : ∀ u a, Integrable (m u a) μ) (hn : ∀ u a, 0 ≤ᵐ[μ] m u a)
    (mass : ∀ u a, (∫ x, m u a x ∂μ) = prior p u a)
    (hb : ∀ v, Measurable fun x => reply x v)
    (moment : ∀ u v a, (∫ x, m u a x*sign (reply x v) ∂μ) =
      prior p u a*dot (conditional h h' u a) v)
    (cuts : ∀ u, ∀ A : Set X, MeasurableSet A →
       (∫ x in A ×ˢ A, J x ∂ν) ≤ ∫ x in A, m u true x + m u false x ∂μ) :
    OneBit p := by
  refine of_density J m reply hJ hJ' total hm hn ?_ hb ?_ cuts
  · intro u
    rw [mass,mass,prior_add]
  · intro u v a b
    rw [mass_of_sign (hm u a) (hb v),mass,moment,factor h h']
    ring

end
end N18.Interpolation.LabelLaw
