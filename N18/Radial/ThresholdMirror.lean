import N18.Radial.ThresholdCriterion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


open Filter
open scoped Topology

namespace Threshold

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

variable {K : X × X → ℝ} {d : X → ℝ} {A B : Set X}

omit [IsFiniteMeasure μ] in
theorem union_inter (hb : MeasurableSet B) (ha : IntegrableOn d A μ)
    (hu : IntegrableOn d (A ∪ B) μ) :
    (∫ x in A ∪ B, d x ∂μ) + (∫ x in A ∩ B, d x ∂μ) =
    (∫ x in A, d x ∂μ) + ∫ x in B, d x ∂μ := by
  have hs : (A ∪ B) \ B = A \ B := by ext; simp
  have hev := setIntegral_sdiff hb hu subset_union_right
  rw [hs] at hev
  linarith only [hev,integral_inter_add_sdiff hb ha]

omit [IsFiniteMeasure μ] in
theorem value_pair (k : Kernel μ K) (hi : Integrable d μ)
    (_ha : MeasurableSet A) (hb : MeasurableSet B) :
    value μ K d A + value μ K d B ≤
      value μ K d (A ∩ B) + value μ K d (A ∪ B) := by
  have hc : (A ×ˢ A) ∩ (B ×ˢ B) = (A ∩ B) ×ˢ (A ∩ B) := by
    ext x
    simp only [mem_inter_iff,mem_prod]
    tauto
  have hs : (A ×ˢ A) ∪ (B ×ˢ B) ⊆ (A ∪ B) ×ˢ (A ∪ B) := by
    rintro x (h|h)
    · exact ⟨Or.inl h.1,Or.inl h.2⟩
    · exact ⟨Or.inr h.1,Or.inr h.2⟩
  have h1 := union_inter (μ := μ.prod μ) (hb.prod hb)
    (k.integrable.integrableOn (s := A ×ˢ A)) k.integrable.integrableOn
  have h2 := union_inter (μ := μ) hb
    (hi.integrableOn (s := A)) hi.integrableOn
  have h3 := setIntegral_mono_set (s := A ×ˢ A ∪ B ×ˢ B) (k.integrable.integrableOn (s := (A ∪ B) ×ˢ (A ∪ B)))
    (ae_of_all _ k.nonneg) (ae_of_all _ fun _ h => hs h)
  rw [hc] at h1
  unfold value cross
  linarith only [h1,h2,h3]

structure Symmetry (μ : Measure X) (K : X × X → ℝ) (d : X → ℝ) (σ : X → X) : Prop where
  inv : Function.Involutive σ
  mp : MeasurePreserving σ μ μ
  cost : ∀ x, d (σ x) = d x
  edge : ∀ x y, K (σ x,σ y) = K (x,y)

variable {σ : X → X} (sym : Symmetry μ K d σ) (k : Kernel μ K) (hd : Measurable d)

omit [IsFiniteMeasure μ] in
theorem preimage_int (mp : MeasurePreserving σ μ μ)
    {f : X → ℝ} (hf : Measurable f) {g : X → ℝ} (hg : ∀ x, f (σ x) = g x)
    (ha : MeasurableSet A) :
    (∫ x in σ ⁻¹' A, g x ∂μ) = ∫ y in A, f y ∂μ := by
  have hh := setIntegral_map (μ := μ) ha (hf.aestronglyMeasurable (μ := μ.map σ))
    mp.measurable.aemeasurable
  rw [mp.map_eq] at hh
  rw [hh]
  exact integral_congr_ae (ae_of_all _ fun x => (hg x).symm)

include sym k
theorem reflect_value (hd : Measurable d) (ha : MeasurableSet A) :
    value μ K d (σ ⁻¹' A) = value μ K d A := by
  have h := preimage_int (sym.mp.prod sym.mp) k.measurable
    (g := K) (fun z => sym.edge z.1 z.2) (ha.prod ha)
  unfold value cross
  rw [preimage_int sym.mp hd sym.cost ha]
  exact congrArg (· - ∫ x in A, d x ∂μ) h

omit [IsFiniteMeasure μ] in
theorem reflect_exposure (ha : MeasurableSet A) (hs : σ ⁻¹' A = A) (x : X) :
    exposure μ K A (σ x) = exposure μ K A x := by
  have a := preimage_int sym.mp (k.measurable.comp (measurable_const.prodMk measurable_id))
    (g := fun y => K (x,y)) (fun y => sym.edge x y) ha
  have b := preimage_int sym.mp (k.measurable.comp (measurable_id.prodMk measurable_const))
    (g := fun y => K (y,x)) (fun y => sym.edge y x) ha
  rw [hs] at a b
  exact congrArg₂ (· + ·) a.symm b.symm

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
