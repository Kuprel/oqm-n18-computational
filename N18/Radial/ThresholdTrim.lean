import N18.Radial.ThresholdEdges

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


open Filter
open scoped Topology

namespace Threshold

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

variable {K : X × X → ℝ} (k : Kernel μ K) {d : X → ℝ}

def nextSet (μ : Measure X) (K : X × X → ℝ) (d : X → ℝ) (A : Set X) :=
  {x | d x ≤ exposure μ K A x}

def trim (μ : Measure X) (K : X × X → ℝ) (d : X → ℝ) (A : Set X) : ℕ → Set X
  | 0 => A
  | n+1 => trim μ K d A n ∩ nextSet μ K d (trim μ K d A n)

theorem trim_anti (μ : Measure X) (K : X × X → ℝ) (d : X → ℝ) (A : Set X) :
    Antitone (trim μ K d A) :=
  antitone_nat_of_succ_le (fun _ => inter_subset_left)

include k

theorem next_meas (hd : Measurable d) (A : Set X) : MeasurableSet (nextSet μ K d A) :=
  measurableSet_le hd (exposure_meas k _)

theorem trim_meas (hd : Measurable d) {A : Set X} (hA : MeasurableSet A)
    (n : ℕ) : MeasurableSet (trim μ K d A n) := by
  induction n with
  | zero => exact hA
  | succ n ih => exact ih.inter (next_meas k hd _)

theorem trim_value (hd : Measurable d) (hi : Integrable d μ) {A : Set X}
    (hA : MeasurableSet A) (n : ℕ) :
    value μ K d A ≤ value μ K d (trim μ K d A n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    refine ih.trans (remove k hi (trim_meas k hd hA n)
      (trim_meas k hd hA (n+1)) inter_subset_left ?_)
    intro x hx
    exact le_of_not_ge fun h => hx.2 ⟨hx.1,h⟩

omit [IsFiniteMeasure μ] in
theorem exposure_lim {s : ℕ → Set X} (hs : ∀ n, MeasurableSet (s n)) (ha : Antitone s) (x : X) :
    Tendsto (fun n => exposure μ K (s n) x) atTop (𝓝 (exposure μ K (⋂ n, s n) x)) :=
  (tendsto_setIntegral_of_antitone hs ha ⟨0,(k.rows x).integrableOn⟩).add
    (tendsto_setIntegral_of_antitone hs ha ⟨0,(k.cols x).integrableOn⟩)

omit [IsFiniteMeasure μ] in
theorem value_lim (hi : Integrable d μ) {s : ℕ → Set X}
    (hs : ∀ n, MeasurableSet (s n)) (ha : Antitone s) :
    Tendsto (fun n => value μ K d (s n)) atTop (𝓝 (value μ K d (⋂ n, s n))) := by
  have h : (⋂ n, s n ×ˢ s n) = (⋂ n, s n) ×ˢ (⋂ n, s n) := by
    ext x
    simp only [mem_iInter,mem_prod,forall_and]
  have hm (n) : MeasurableSet (s n ×ˢ s n) := (hs n).prod (hs n)
  have hm' : Antitone (fun n => s n ×ˢ s n) := fun i j e => Set.prod_mono (ha e) (ha e)
  have t := tendsto_setIntegral_of_antitone hm hm' ⟨0,k.integrable.integrableOn⟩
  rw [h] at t
  exact t.sub (tendsto_setIntegral_of_antitone hs ha ⟨0,hi.integrableOn⟩)

/-- Delete loss-making points to obtain a decreasing sequence. The limit
admits an extension to a threshold set whose value is at least as high. -/
theorem improve (hd : Measurable d) (hi : Integrable d μ) {A : Set X} (hA : MeasurableSet A) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ nextSet μ K d B ∧
      value μ K d A ≤ value μ K d (nextSet μ K d B) := by
  let s := trim μ K d A
  let B := ⋂ n, s n
  have ha : Antitone s := trim_anti μ K d A
  have hm : ∀ n, MeasurableSet (s n) := trim_meas k hd hA
  have hb : MeasurableSet B := MeasurableSet.iInter hm
  have sub : B ⊆ nextSet μ K d B := by
    intro x hx
    refine ge_of_tendsto' (exposure_lim k hm ha x) ?_
    intro n
    have he : x ∈ trim μ K d A (n+1) := mem_iInter.mp hx (n+1)
    exact he.2
  refine ⟨B,hb,sub,?_⟩
  have h1 : value μ K d A ≤ value μ K d B :=
    ge_of_tendsto' (value_lim k hi hm ha) (trim_value k hd hi hA)
  exact h1.trans (grow k hi (next_meas k hd B) hb sub fun _ h => h.1)

end Threshold

end
end N18.Interpolation.LabelLaw.Ball
