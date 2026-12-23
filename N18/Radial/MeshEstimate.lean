import N18.Radial.MeshInterior

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers.Weights
open Finset
variable {K : Type} [Fintype K] (W : Weights K)

theorem under_ae {v : K → ℝ} {d : Table → ℝ} (hd : Integrable d tableLaw)
    (h : ∀ᵐ x ∂tableLaw, W.evaluate v x ≤ d x) (A : Set Table) :
    ∑ i, W.fraction A i * v i ≤ ∫ x in A, d x ∂tableLaw := by
  rw [W.sum_eq]
  exact integral_mono_ae (W.evaluate_int v).integrableOn hd.integrableOn
    (ae_restrict_of_ae h)

theorem over_ae {v : K → ℝ} {d : Table → ℝ} (hd : Integrable d tableLaw)
    (h : ∀ᵐ x ∂tableLaw, d x ≤ W.evaluate v x) (A : Set Table) :
    (∫ x in A, d x ∂tableLaw) ≤ ∑ i, W.fraction A i * v i := by
  rw [W.sum_eq]
  exact integral_mono_ae hd.integrableOn (W.evaluate_int v).integrableOn
    (ae_restrict_of_ae h)

theorem complement_ae {v : K → ℝ} {d : Table → ℝ} (hd : Integrable d tableLaw)
    (h : ∀ᵐ x ∂tableLaw, d x ≤ W.evaluate v x) (hv : ∀ i, 0 ≤ v i)
    {A : Set Table} (ha : MeasurableSet A) :
    (∫ x in Aᶜ, d x ∂tableLaw) ≤ ∑ i, (1-W.fraction A i) * v i := by
  refine (W.over_ae hd h Aᶜ).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hv i))
  rw [le_sub_iff_add_le,add_comm,fraction,fraction,← add_div,integral_add_compl ha (W.int i)]
  exact (div_le_one (W.pos i)).mpr (W.capacity i)

structure Estimate (W : Weights K) (H : K → Slices) (w : K → ℝ) (ε : ℝ) : Prop where
  features : ∀ s b (q : Node), q.valid = true → ∀ i, ∀ᵐ x ∂tableLaw,
    feature s b q i x ≤ W.evaluate (fun j => H j s b q i) x
  lower : ∀ᵐ x ∂tableLaw, W.evaluate w x ≤ sizeWeight x
  error : ∃ e : Table → ℝ, Integrable e tableLaw ∧ (∀ x, 0 ≤ e x) ∧
    (∫ x, e x ∂tableLaw) ≤ ε ∧ (∀ᵐ x ∂tableLaw, sizeWeight x ≤ W.evaluate w x + e x)

variable {W} {H : K → Slices} {w : K → ℝ} {ε t δ : ℝ}
    (B : W.Estimate H w ε) {A : Set Table}
    (ha : MeasurableSet A)
    (hs : NorthSize.q (northTag ⁻¹' A) ∈ Icc (t+ε) δ)

include B ha hs in
theorem Estimate.size : ∑ i, W.fraction A i * w i ∈ Icc t δ := by
  rw [← size_integral ha] at hs
  have hi : Integrable sizeWeight tableLaw := column_integrable _ _ NorthSize.weight_int
  refine ⟨?_,(W.under_ae hi B.lower A).trans hs.2⟩
  obtain ⟨e,he,hn,ht,hh⟩ := B.error
  rw [W.sum_eq]
  have sub : (∫ x in A, e x ∂tableLaw) ≤ ε :=
    (setIntegral_le_integral he (ae_of_all _ hn)).trans ht
  have hv := integral_mono_ae hi.integrableOn ((W.evaluate_int w).add he).integrableOn
    (ae_restrict_of_ae (s := A) hh)
  simp only [Pi.add_apply] at hv
  rw [integral_add (W.evaluate_int w).integrableOn he.integrableOn] at hv
  linarith only [hs.1,hv,sub]

def Estimate.sample (B : W.Estimate H w ε) (ha : MeasurableSet A)
    (hs : NorthSize.q (northTag ⁻¹' A) ∈ Icc (t+ε) δ) : Sample A H w t δ where
  s := W.fraction A
  nonneg i := (W.range A i).1
  upper i := (W.range A i).2
  size := B.size ha hs
  dominates := by
    intro s b q hq i
    rw [← feature_integral ha s b hq i]
    exact W.over_ae (column_integrable _ _ (Node.component_int hq i)) (B.features s b q hq i) A

end Offers.Weights
end
end N18.Interpolation.LabelLaw.Ball
