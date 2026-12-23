import N18.Radial.LabelMoment
import Mathlib.MeasureTheory.MeasurableSpace.Prod

namespace N18.Interpolation.LabelLaw
open MeasureTheory Set
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

/-- Give both signs a copy of the reference measure. -/
def both (μ : Measure X) :=
  μ.map (fun x => (x,true)) + μ.map (fun x => (x,false))

theorem integrable_both {f : X × Bool → ℝ} :
    Integrable f (both μ) ↔
    Integrable (fun x => f (x,true)) μ ∧ Integrable (fun x => f (x,false)) μ := by
  rw [both,integrable_add_measure,(measurableEmbedding_prod_mk_right true).integrable_map_iff,
    (measurableEmbedding_prod_mk_right false).integrable_map_iff]
  rfl

theorem integral_both {f : X × Bool → ℝ} (hf : Integrable f (both μ)) :
    (∫ x, f x ∂both μ) = ∫ x, f (x,true) + f (x,false) ∂μ := by
  have h := integrable_both.mp hf
  unfold both at hf ⊢
  rw [integral_add_measure (integrable_add_measure.mp hf).1 (integrable_add_measure.mp hf).2,
    (measurableEmbedding_prod_mk_right true).integral_map,
    (measurableEmbedding_prod_mk_right false).integral_map, integral_add h.1 h.2]

def split (f : X → ℝ) (x : X × Bool) : ℝ := max 0 (sign x.2 * f x.1)

def response (b : X → Direction → Bool) (x : X × Bool) (v : Direction) :=
  if x.2 then b x.1 v else !(b x.1 v)

theorem response_meas {b : X → Direction → Bool} {v : Direction}
    (hb : Measurable (fun x => b x v)) :
    Measurable fun x => response b x v := by
  have h : MeasurableSet {x : X × Bool | x.2 = true} :=
    measurable_snd (measurableSet_singleton true)
  exact Measurable.ite h (hb.comp measurable_fst)
    ((measurable_of_finite (fun t : Bool => !t)).comp (hb.comp measurable_fst))

theorem split_integrable {f : X → ℝ} (hf : Integrable f μ) :
    Integrable (split f) (both μ) := by
  rw [integrable_both]
  constructor
  · exact (integrable_zero _ _ _).sup (hf.const_mul (sign true))
  · exact (integrable_zero _ _ _).sup (hf.const_mul (sign false))

theorem split_mass {f : X → ℝ} (hf : Integrable f μ) :
    (∫ x, split f x ∂both μ) = ∫ x, |f x| ∂μ := by
  rw [integral_both (split_integrable hf)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  simp [split,sign]
  rcases le_total 0 (f x) with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]
  · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]

theorem split_moment {f : X → ℝ} (hf : Integrable f μ)
    {b : X → Direction → Bool} {v : Direction} (hb : Measurable (fun x => b x v)) :
    (∫ x, split f x*sign (response b x v) ∂both μ) =
      ∫ x, f x*sign (b x v) ∂μ := by
  rw [integral_both (sign_integrable (split_integrable hf) (response_meas hb))]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have e : max 0 (f x) - max 0 (-f x) = f x := by
    rcases le_total 0 (f x) with h|h
    · rw [max_eq_right h,max_eq_left (neg_nonpos.mpr h),sub_zero]
    · rw [max_eq_left h,max_eq_right (neg_nonneg.mpr h),zero_sub,neg_neg]
  cases h : b x v <;> simp [split,response,sign,h] <;> linarith only [e]

/-- A signed response density reduces each conditional law to an
absolute-mass identity and a signed first-moment identity. -/
theorem of_signed {p : ℝ} (h : 1/2 ≤ p) (h' : p < 1)
    {ν : Measure ((X × Bool) × (X × Bool))}
    (J : (X × Bool) × (X × Bool) → ℝ)
    (f : Direction → Bool → X → ℝ) (b : X → Direction → Bool)
    (hJ : Integrable J ν) (hJ' : 0 ≤ᵐ[ν] J) (total : ∫ x, J x ∂ν = 1)
    (hf : ∀ u a, Integrable (f u a) μ)
    (mass : ∀ u a, (∫ x, |f u a x| ∂μ) = prior p u a)
    (hb : ∀ v, Measurable fun x => b x v)
    (moment : ∀ u v a, (∫ x, f u a x*sign (b x v) ∂μ) =
      prior p u a*dot (conditional h h' u a) v)
    (cuts : ∀ u, ∀ A : Set (X × Bool), MeasurableSet A →
       (∫ x in A ×ˢ A, J x ∂ν) ≤ ∫ x in A,
         split (f u true) x + split (f u false) x ∂both μ) :
    OneBit p := by
  exact of_moments h h' J (fun u a => split (f u a)) (response b) hJ hJ' total
    (fun u a => split_integrable (hf u a))
    (fun _ _ => ae_of_all _ fun _ => le_max_left _ _)
    (fun u a => (split_mass (hf u a)).trans (mass u a))
    (fun v => response_meas (hb v))
    (fun u v a => (split_moment (hf u a) (hb v)).trans (moment u v a)) cuts

end
end N18.Interpolation.LabelLaw
