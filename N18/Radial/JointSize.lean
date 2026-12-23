import N18.Radial.JointWeights

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers.Weights
open Finset
variable {K : Type} [Fintype K] (W : Weights K)

theorem weighted_size {w : K → ℝ} {e : Table → ℝ} {ε : ℝ}
    (he : Integrable e tableLaw) (hn : ∀ x, 0 ≤ e x)
    (ht : (∫ x, e x ∂tableLaw) ≤ ε)
    (h : ∀ x, W.evaluate w x ≤ sizeWeight x)
    (hh : ∀ x, sizeWeight x ≤ W.evaluate w x + e x)
    {A : Set Table} (ha : MeasurableSet A) :
    ∑ i, W.fraction A i * w i ∈
      Icc (NorthSize.q (northTag ⁻¹' A)-ε) (NorthSize.q (northTag ⁻¹' A)) := by
  rw [← size_integral ha]
  have hi : Integrable sizeWeight tableLaw := column_integrable _ _ NorthSize.weight_int
  refine ⟨sub_le_iff_le_add.mpr ?_,W.under hi h A⟩
  rw [W.sum_eq]
  have sub : (∫ x in A, e x ∂tableLaw) ≤ ε :=
    (setIntegral_le_integral he (ae_of_all _ hn)).trans ht
  refine le_trans ?_ (add_le_add (le_refl _) sub)
  rw [← integral_add (W.evaluate_int w).integrableOn he.integrableOn]
  exact integral_mono hi.integrableOn ((W.evaluate_int w).add he).integrableOn hh

variable {H : K → Slices} {w : K → ℝ} {ε : ℝ}

structure Bound (W : Weights K) (H : K → Slices) (w : K → ℝ) (ε : ℝ) : Prop where
  features : ∀ s b (q : Node), q.valid = true → ∀ i x,
    feature s b q i x ≤ W.evaluate (fun j => H j s b q i) x
  lower : ∀ x, W.evaluate w x ≤ sizeWeight x
  error : ∃ e : Table → ℝ, Integrable e tableLaw ∧ (∀ x, 0 ≤ e x) ∧
    (∫ x, e x ∂tableLaw) ≤ ε ∧ (∀ x, sizeWeight x ≤ W.evaluate w x + e x)

variable {W}

theorem Bound.size (b : W.Bound H w ε) {A : Set Table} (ha : MeasurableSet A)
    {t δ : ℝ} (hs : NorthSize.q (northTag ⁻¹' A) ∈ Icc (t+ε) δ) :
    ∑ i, W.fraction A i * w i ∈ Icc t δ := by
  obtain ⟨e,he,hn,ht,hh⟩ := b.error
  have v := W.weighted_size he hn ht b.lower hh ha
  exact ⟨(le_sub_iff_add_le.mpr hs.1).trans v.1,v.2.trans hs.2⟩

def Bound.sample (b : W.Bound H w ε) {A : Set Table} (ha : MeasurableSet A)
    {t δ : ℝ} (hs : NorthSize.q (northTag ⁻¹' A) ∈ Icc (t+ε) δ) : Sample A H w t δ where
  s := W.fraction A
  nonneg i := (W.range A i).1
  upper i := (W.range A i).2
  size := b.size ha hs
  dominates := W.dominate b.features ha

end Offers.Weights
end
end N18.Interpolation.LabelLaw.Ball
