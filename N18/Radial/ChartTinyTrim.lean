import N18.Radial.ChartTinyEnergy
import N18.Radial.ThresholdTrim

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Threshold Filter


open scoped Topology
variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
   {I : Type} [Fintype I] {f : I → X → ℝ} {K : I → I → ℝ}

def link (K : I → I → ℝ) (f : I → X → ℝ) (z : X × X) :=
  ∑ i, ∑ j, K i j * f i z.1 * f j z.2

def totals (μ : Measure X) (f : I → X → ℝ) (A : Set X) (i : I) :=
  ∫ x in A, f i x ∂μ

def quote (K : I → I → ℝ) (m : I → ℝ) (i : I) :=
  ∑ j, K i j * m j

def bill (f : I → X → ℝ) (v : I → ℝ) (x : X) :=
  ∑ i, f i x * v i

def quadratic (K : I → I → ℝ) (m : I → ℝ) :=
  ∑ i, ∑ j, K i j * m i * m j

omit [MeasurableSpace X] in
theorem link_symm (hs : ∀ i j, K i j = K j i) (f : I → X → ℝ) (x y : X) :
    link K f (x,y) = link K f (y,x) := by
  rw [link,link,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [hs j i]
  ring

omit [IsFiniteMeasure μ] in
theorem link_kernel (hn : ∀ i x, 0 ≤ f i x) (hm : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (f i) μ)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i) :
    Kernel μ (link K f) := by
  have row (x : X) : Integrable (fun y => link K f (x,y)) μ :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      (hi j).const_mul (K i j * f i x)
  refine ⟨?_,?_,?_,row,?_⟩
  · exact fun _ => sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hk i j) (hn i _)) (hn j _)
  · exact Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ =>
        (measurable_const.mul ((hm i).comp measurable_fst)).mul ((hm j).comp measurable_snd)
  · exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((hi i).const_mul (K i j)).mul_prod (hi j)
  · intro x
    simp_rw [link_symm hs f _ x]
    exact row x

omit [IsFiniteMeasure μ] in
theorem link_integral (hi : ∀ i, Integrable (f i) μ) (K : I → I → ℝ)
    (x : X) (A : Set X) :
    (∫ y in A, link K f (x,y) ∂μ) = bill f (quote K (totals μ f A)) x := by
  unfold link bill quote totals
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((hi j).const_mul (K i j * f i x)).integrableOn]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => ((hi j).const_mul (K i j * f i x)).integrableOn,
    mul_sum]
  exact sum_congr rfl fun j _ => by rw [integral_const_mul]; ring

omit [IsFiniteMeasure μ] in
theorem link_exposure (hi : ∀ i, Integrable (f i) μ)
    (hs : ∀ i j, K i j = K j i) (A : Set X) (x : X) :
    exposure μ (link K f) A x = 2 * bill f (quote K (totals μ f A)) x := by
  unfold exposure
  simp_rw [link_symm hs f _ x]
  rw [link_integral hi, two_mul]

theorem link_cross (hi : ∀ i, Integrable (f i) μ)
    (h : Kernel μ (link K f)) (A : Set X) :
    cross μ (link K f) A A = quadratic K (totals μ f A) := by
  rw [row_cross h]
  simp_rw [link_integral hi]
  unfold bill quadratic
  rw [integral_finsetSum _ fun i _ =>
    ((hi i).mul_const (quote K (totals μ f A) i)).integrableOn]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_mul_const,quote,mul_sum]
  exact sum_congr rfl fun j _ => by unfold totals; ring

/-- A loss-making cut contains a loss-making subcut on which each demand
is bounded by the price from the subcut itself. -/
theorem trim_bad {d : X → ℝ} {A : Set X}
    (hn : ∀ i x, 0 ≤ f i x) (hm : ∀ i, Measurable (f i))
    (hi : ∀ i, Integrable (f i) μ)
    (hk : ∀ i j, 0 ≤ K i j) (hs : ∀ i j, K i j = K j i)
    (hd : Measurable d) (hd' : Integrable d μ) (ha : MeasurableSet A)
    (bad : 2*(∫ x in A, d x ∂μ) < quadratic K (totals μ f A)) :
    ∃ B ⊆ A, MeasurableSet B ∧ 2*(∫ x in B, d x ∂μ) < quadratic K (totals μ f B) ∧
      ∀ x ∈ B, d x ≤ bill f (quote K (totals μ f B)) x := by
  let F := link K f
  let d' := fun x => 2 * d x
  let s := trim μ F d' A
  let B := ⋂ n, s n
  have h : Kernel μ F := link_kernel hn hm hi hk hs
  have h0 : Measurable d' := measurable_const.mul hd
  have h1 : Integrable d' μ := hd'.const_mul _
  have hs' : Antitone s := trim_anti _ _ _ _
  have hm' : ∀ n, MeasurableSet (s n) := trim_meas h h0 ha
  have hB : B ⊆ A := iInter_subset s 0
  refine ⟨B,hB,MeasurableSet.iInter hm',?_,?_⟩
  · have p : value μ F d' A ≤ value μ F d' B :=
      ge_of_tendsto' (value_lim h h1 hm' hs') (trim_value h h0 h1 ha)
    unfold value F d' at p
    rw [integral_const_mul,integral_const_mul,link_cross hi h,link_cross hi h] at p
    linarith only [bad,p]
  · intro x hx
    have p : d' x ≤ exposure μ F B x := by
      refine ge_of_tendsto' (exposure_lim h hm' hs' x) ?_
      intro n
      exact (show x ∈ trim μ F d' A (n+1) from mem_iInter.mp hx (n+1)).2
    unfold d' F at p
    rw [link_exposure hi hs] at p
    linarith only [p]


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
