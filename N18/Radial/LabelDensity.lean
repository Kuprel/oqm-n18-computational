import N18.Radial.LabelLaw
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity

namespace N18.Interpolation.LabelLaw
open MeasureTheory Set
noncomputable section

variable {X : Type} [MeasurableSpace X] {μ : Measure X}

def weighted (μ : Measure X) (f : X → ℝ) := μ.withDensity fun x => ENNReal.ofReal (f x)

theorem weighted_finite {f : X → ℝ} (hf : Integrable f μ) : IsFiniteMeasure (weighted μ f) :=
  isFiniteMeasure_withDensity hf.lintegral_lt_top.ne

theorem weighted_real {f : X → ℝ} (hf : Integrable f μ) (hn : 0 ≤ᵐ[μ] f)
    {s : Set X} (hs : MeasurableSet s) :
    (weighted μ f).real s = ∫ x in s, f x ∂μ := by
  rw [weighted, measureReal_def, withDensity_apply _ hs,
    integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_ae hn)
      hf.integrableOn.aestronglyMeasurable]

/-- Include Alice's sign in the target law while using a single common
reference measure on Bob's response labels. -/
def tagged (μ : Measure X) (m : Bool → X → ℝ) : Measure (X × Bool) :=
  (weighted μ (m true)).map (fun x => (x,true)) +
  (weighted μ (m false)).map (fun x => (x,false))

theorem tagged_real {m : Bool → X → ℝ} (hm : ∀ a, Integrable (m a) μ)
    (hn : ∀ a, 0 ≤ᵐ[μ] m a) {s : Set (X × Bool)} (hs : MeasurableSet s) :
    (tagged μ m).real s =
      (∫ x in {x | (x,true) ∈ s}, m true x ∂μ) + ∫ x in {x | (x,false) ∈ s}, m false x ∂μ := by
  have hu := weighted_finite (hm true)
  have hv := weighted_finite (hm false)
  have ht (a : Bool) : Measurable fun x : X => (x,a) := measurable_id.prodMk measurable_const
  rw [tagged,measureReal_add_apply, map_measureReal_apply (ht true) hs,
    map_measureReal_apply (ht false) hs,weighted_real (hm true) (hn true) ((ht true) hs),
    weighted_real (hm false) (hn false) ((ht false) hs)]
  rfl

theorem tagged_label {m : Bool → X → ℝ} (hm : ∀ a, Integrable (m a) μ)
    (hn : ∀ a, 0 ≤ᵐ[μ] m a) {s : Set X} (hs : MeasurableSet s) :
    (tagged μ m).real (s ×ˢ univ) = ∫ x in s, m true x + m false x ∂μ := by
  rw [tagged_real hm hn (hs.prod MeasurableSet.univ),
    integral_add (hm true).integrableOn (hm false).integrableOn]
  simp

theorem tagged_reply {m : Bool → X → ℝ} (hm : ∀ a, Integrable (m a) μ)
    (hn : ∀ a, 0 ≤ᵐ[μ] m a) {b : X → Bool} (hb : Measurable b) (a k : Bool) :
    (tagged μ m).real {x | (x.2,b x.1) = (a,k)} = ∫ x in {x | b x = k}, m a x ∂μ := by
  have hs : MeasurableSet {x : X × Bool | (x.2,b x.1) = (a,k)} :=
    (measurable_snd.prodMk (hb.comp measurable_fst)) (measurableSet_singleton (a,k))
  rw [tagged_real hm hn hs]
  cases a <;> simp

/-- It suffices to give a joint density for the two offers and one
density per Alice outcome, with a common measurable response map. -/
theorem of_density {p : ℝ} {ν : Measure (X × X)}
    (J : X × X → ℝ) (m : Direction → Bool → X → ℝ)
    (reply : X → Direction → Bool)
    (hJ : Integrable J ν) (hJ' : 0 ≤ᵐ[ν] J) (total : ∫ x, J x ∂ν = 1)
    (hm : ∀ u a, Integrable (m u a) μ) (hn : ∀ u a, 0 ≤ᵐ[μ] m u a)
    (mass : ∀ u, (∫ x, m u true x ∂μ) + (∫ x, m u false x ∂μ) = 1)
    (hb : ∀ v, Measurable fun x => reply x v)
    (law : ∀ u v a b, (∫ x in {x | reply x v = b}, m u a x ∂μ) = born p u v a b)
    (cuts : ∀ u, ∀ A : Set X, MeasurableSet A →
       (∫ x in A ×ˢ A, J x ∂ν) ≤ ∫ x in A, m u true x + m u false x ∂μ) :
    OneBit p := by
  have pair : IsProbabilityMeasure (weighted ν J) := by
    rw [isProbabilityMeasure_iff_real,weighted_real hJ hJ' MeasurableSet.univ]
    simpa using total
  have prob (u : Direction) : IsProbabilityMeasure (tagged μ (m u)) := by
    rw [isProbabilityMeasure_iff_real,tagged_real (hm u) (hn u) MeasurableSet.univ]
    simpa using mass u
  let L : LabelLaw p X := {
    pair := weighted ν J
    target := fun u => tagged μ (m u)
    reply := reply
    pair_prob := pair
    target_prob := prob
    reply_meas := hb
    law := fun u v a b => (tagged_reply (hm u) (hn u) (hb v) a b).trans (law u v a b)
  }
  apply L.oneBit
  intro u A hA
  change (weighted ν J).real (A ×ˢ A) ≤ (tagged μ (m u)).real (A ×ˢ univ)
  rw [weighted_real hJ hJ' (hA.prod hA),tagged_label (hm u) (hn u) hA]
  exact cuts u A hA

end
end N18.Interpolation.LabelLaw
