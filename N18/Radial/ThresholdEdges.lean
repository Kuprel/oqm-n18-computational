import N18.Radial.BridgeCriterion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


open Filter
open scoped Topology

namespace Threshold

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- The two arguments may play different roles in the pair law. -/
structure Kernel (μ : Measure X) (K : X × X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ K x
  measurable : Measurable K
  integrable : Integrable K (μ.prod μ)
  rows : ∀ x, Integrable (fun y => K (x,y)) μ
  cols : ∀ x, Integrable (fun y => K (y,x)) μ

def cross (μ : Measure X) (K : X × X → ℝ) (A B : Set X) :=
  ∫ z in A ×ˢ B, K z ∂μ.prod μ

def value (μ : Measure X) (K : X × X → ℝ) (d : X → ℝ) (A : Set X) :=
  cross μ K A A - ∫ x in A, d x ∂μ

def exposure (μ : Measure X) (K : X × X → ℝ) (A : Set X) (x : X) :=
  (∫ y in A, K (x,y) ∂μ) + ∫ y in A, K (y,x) ∂μ

variable {K : X × X → ℝ} (k : Kernel μ K) {d : X → ℝ} {A B : Set X}
include k

omit [IsFiniteMeasure μ] in
theorem cross_nn (A B : Set X) : 0 ≤ cross μ K A B :=
  integral_nonneg k.nonneg

theorem row_int (B : Set X) : Integrable (fun x => ∫ y in B, K (x,y) ∂μ) μ := by
  have hi := k.integrable.integrableOn (s := (univ : Set X) ×ˢ B)
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hi
  exact hi.integral_prod_left

theorem col_int (A : Set X) : Integrable (fun y => ∫ x in A, K (x,y) ∂μ) μ := by
  have hi := k.integrable.integrableOn (s := A ×ˢ (univ : Set X))
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hi
  exact hi.integral_prod_right

theorem exposure_meas (A : Set X) : Measurable (exposure μ K A) :=
  (k.measurable.stronglyMeasurable.integral_prod_right' (ν := μ.restrict A)).measurable.add
    (k.measurable.stronglyMeasurable.integral_prod_left' (μ := μ.restrict A)).measurable

theorem row_cross (A B : Set X) :
    cross μ K A B = ∫ x in A, ∫ y in B, K (x,y) ∂μ ∂μ :=
  setIntegral_prod K k.integrable.integrableOn

theorem col_cross (A B : Set X) :
    cross μ K A B = ∫ y in B, ∫ x in A, K (x,y) ∂μ ∂μ := by
  have hi := k.integrable.integrableOn (s := A ×ˢ B)
  rw [IntegrableOn,← Measure.prod_restrict] at hi
  rw [cross,← Measure.prod_restrict,integral_prod_symm _ hi]

theorem cross_left (hB : MeasurableSet B) (h : B ⊆ A) (C : Set X) :
    cross μ K (A \ B) C = cross μ K A C - cross μ K B C := by
  rw [row_cross k,row_cross k,row_cross k,setIntegral_sdiff hB (row_int k C).integrableOn h]

theorem cross_right (hB : MeasurableSet B) (h : B ⊆ A) (C : Set X) :
    cross μ K C (A \ B) = cross μ K C A - cross μ K C B := by
  rw [col_cross k,col_cross k,col_cross k,setIntegral_sdiff hB (col_int k C).integrableOn h]

theorem exposure_eq (A B : Set X) :
    (∫ x in B, exposure μ K A x ∂μ) = cross μ K B A + cross μ K A B := by
  unfold exposure
  rw [integral_add (row_int k A).integrableOn (col_int k A).integrableOn,← row_cross k,← col_cross k]

theorem remove (hd : Integrable d μ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : B ⊆ A) (hr : ∀ x ∈ A \ B, exposure μ K A x ≤ d x) :
    value μ K d A ≤ value μ K d B := by
  have he := setIntegral_mono_on ((row_int k A).add (col_int k A)).integrableOn
    hd.integrableOn (hA.diff hB) hr
  change (∫ x in A \ B, exposure μ K A x ∂μ) ≤ ∫ x in A \ B, d x ∂μ at he
  rw [exposure_eq k,cross_left k hB h,cross_right k hB h,setIntegral_sdiff hB hd.integrableOn h] at he
  have hx := cross_nn k (A \ B) (A \ B)
  rw [cross_left k hB h,cross_right k hB h,cross_right k hB h] at hx
  unfold value
  linarith only [he,hx]

theorem grow (hd : Integrable d μ) (hA : MeasurableSet A)
    (hB : MeasurableSet B) (h : B ⊆ A) (hr : ∀ x ∈ A \ B, d x ≤ exposure μ K B x) :
    value μ K d B ≤ value μ K d A := by
  have he := setIntegral_mono_on hd.integrableOn
    ((row_int k B).add (col_int k B)).integrableOn (hA.diff hB) hr
  change (∫ x in A \ B, d x ∂μ) ≤ ∫ x in A \ B, exposure μ K B x ∂μ at he
  rw [exposure_eq k,cross_left k hB h,cross_right k hB h,setIntegral_sdiff hB hd.integrableOn h] at he
  have hx := cross_nn k (A \ B) (A \ B)
  rw [cross_left k hB h,cross_right k hB h,cross_right k hB h] at hx
  unfold value
  linarith only [he,hx]

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
