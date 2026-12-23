import N18.Radial.ThresholdMirror

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


open Filter
open scoped Topology

namespace Threshold

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

variable {K : X × X → ℝ} {d : X → ℝ} {A : Set X} {σ : X → X}
variable (sym : Symmetry μ K d σ) (k : Kernel μ K) (hd : Measurable d)

include sym k hd

theorem reflect_cut (hi : Integrable d μ) (hA : MeasurableSet A) :
    ∃ T : Set X, MeasurableSet T ∧ σ ⁻¹' T = T ∧ value μ K d A ≤ value μ K d T := by
  have ht := sym.mp.measurable hA
  have he := value_pair k hi hA ht
  rw [reflect_value sym k hd hA] at he
  rcases le_total (value μ K d (A ∩ σ ⁻¹' A)) (value μ K d (A ∪ σ ⁻¹' A)) with h|h
  · refine ⟨_,hA.union ht,?_,by linarith only [he,h]⟩
    ext x
    simp [sym.inv x,or_comm]
  · refine ⟨_,hA.inter ht,?_,by linarith only [he,h]⟩
    ext x
    simp [sym.inv x,and_comm]

theorem reflect_trim (hA : MeasurableSet A) (hs : σ ⁻¹' A = A) (n : ℕ) :
    σ ⁻¹' trim μ K d A n = trim μ K d A n := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [trim,preimage_inter,ih]
    have he := reflect_exposure sym k (trim_meas k hd hA n) ih
    congr 1
    ext x
    simp only [mem_preimage,nextSet,mem_ofPred_eq,sym.cost,he]

theorem reflect_improve (hi : Integrable d μ) (hA : MeasurableSet A) :
    ∃ B : Set X, MeasurableSet B ∧ σ ⁻¹' B = B ∧
      value μ K d A ≤ value μ K d (nextSet μ K d B) := by
  obtain ⟨T,ht,hs,he⟩ := reflect_cut sym k hd hi hA
  let s := trim μ K d T
  let B := ⋂ n, s n
  have ha : Antitone s := trim_anti μ K d T
  have hm : ∀ n, MeasurableSet (s n) := trim_meas k hd ht
  have hb : MeasurableSet B := MeasurableSet.iInter hm
  have sub : B ⊆ nextSet μ K d B := by
    intro x hx
    refine ge_of_tendsto' (exposure_lim k hm ha x) ?_
    intro n
    have hx' : x ∈ trim μ K d T (n+1) := mem_iInter.mp hx (n+1)
    exact hx'.2
  have hb' : σ ⁻¹' B = B := by
    unfold B s
    rw [preimage_iInter]
    simp_rw [reflect_trim sym k hd ht hs]
  refine ⟨B,hb,hb',he.trans ?_⟩
  have h1 : value μ K d T ≤ value μ K d B :=
    ge_of_tendsto' (value_lim k hi hm ha) (trim_value k hd hi ht)
  exact h1.trans (grow k hi (next_meas k hd B) hb sub fun _ h => h.1)

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
