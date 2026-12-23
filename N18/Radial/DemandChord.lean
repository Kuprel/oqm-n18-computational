import N18.Radial.Chord
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace N18.Interpolation.Chord
open MeasureTheory Filter Set
open scoped Topology
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {U : Set ℝ}
variable {F D E : ℝ → Ω → ℝ}

/-- A derivative on a neighborhood of the parameter interval, with
a single integrable bound for differentiating under the integral. -/
structure UnderIntegral (μ : Measure Ω) (U : Set ℝ) (F D : ℝ → Ω → ℝ) : Prop where
  meas : ∀ y ∈ U, Measurable (F y)
  source : ∀ y ∈ U, Integrable (F y) μ
  target : ∀ y ∈ U, Integrable (D y) μ
  bound : ∃ B, Integrable B μ ∧ ∀ y ∈ U, ∀ i, |D y i| ≤ B i
  diff : ∀ y ∈ U, ∀ i, HasDerivAt (fun x => F x i) (D y i) y

theorem times_sign {s v : Ω → ℝ} (h : Measurable s)
    (ht : ∀ i, |s i| ≤ 1) (hv : Integrable v μ) :
    Integrable (fun i => s i * v i) μ :=
  hv.bdd_mul h.aestronglyMeasurable (ae_of_all μ fun i => (Real.norm_eq_abs _).trans_le (ht i))

def weighted (μ : Measure Ω) (s : Ω → ℝ) (F : ℝ → Ω → ℝ) (y : ℝ) :=
  ∫ i, s i * F y i ∂μ

theorem UnderIntegral.weighted_deriv (g : UnderIntegral μ U F D)
    (ho : IsOpen U) {s : Ω → ℝ} (h : Measurable s) (ht : ∀ i, |s i| ≤ 1)
    {y : ℝ} (hy : y ∈ U) :
    HasDerivAt (weighted μ s F) (weighted μ s D y) y := by
  obtain ⟨B,hB,hb⟩ := g.bound
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x i => s i * F x i) (F' := fun x i => s i * D x i)
    (ho.mem_nhds hy) ?_ (times_sign h ht (g.source _ hy))
    (times_sign h ht (g.target _ hy)).aestronglyMeasurable ?_ hB ?_).2
  · filter_upwards [ho.mem_nhds hy] with x hx
    exact (times_sign h ht (g.source _ hx)).aestronglyMeasurable
  · refine ae_of_all _ fun i x hx => ?_
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (ht i)).trans (hb _ hx i)
  · exact ae_of_all _ fun i x hx => (g.diff _ hx i).const_mul _

theorem weighted_bound {s v : Ω → ℝ} (h : Measurable s) (ht : ∀ i, |s i| ≤ 1)
    (hv : Integrable v μ) :
    |∫ i, s i * v i ∂μ| ≤ ∫ i, |v i| ∂μ := by
  refine abs_integral_le_integral_abs.trans
    (integral_mono (times_sign h ht hv).abs hv.abs fun i => ?_)
  change |s i * v i| ≤ |v i|
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ht i)

/-- A fixed complement can retain the positive branch, the negative branch,
both or neither. The active signed coefficient is chosen at one parameter. -/
def selector (A B f : Ω → ℝ) (i : Ω) := if 0 ≤ f i then A i else -B i

omit [MeasurableSpace Ω] in
theorem selector_le {A B f g : Ω → ℝ} (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i) (i : Ω) :
    selector A B f i * g i ≤ selector A B g i * g i := by
  unfold selector
  split <;> split <;> first | exact le_rfl | nlinarith [ha i,hb i]

omit [MeasurableSpace Ω] in
theorem selector_eq (A B f : Ω → ℝ) (i : Ω) :
    selector A B f i * f i = A i * max (f i) 0 + B i * max (-f i) 0 := by
  by_cases h : 0 ≤ f i
  · simp [selector,h]
  · have hn := le_of_not_ge h
    simp [selector,h,max_eq_right hn,max_eq_left (neg_nonneg.mpr hn)]

/-- Total demand is fixed, so the deficit of a cut is its trapped
probability minus one plus the demand on the complement. The first
two terms are affine in either interpolation variable. -/
theorem demand_support (h : UnderIntegral μ U F D) (h' : UnderIntegral μ U D E)
    (ho : IsOpen U) {a b K : ℝ} (hi : Icc a b ⊆ U)
    (hk : ∀ y ∈ Icc a b, (∫ i, |E y i| ∂μ) ≤ K)
    (A B : Ω → ℝ) (ha : Measurable A) (hb : Measurable B)
    (ha' : ∀ i, A i ∈ Icc (0:ℝ) 1) (hb' : ∀ i, B i ∈ Icc (0:ℝ) 1)
    (p q : ℝ) :
    Support (fun y => p+q*y + ∫ i, A i * max (F y i) 0 + B i * max (-F y i) 0 ∂μ) K a b := by
  intro x hx
  let s (y : ℝ) := selector A B (F y)
  have sm (y) (hy : y ∈ U) : Measurable (s y) :=
    Measurable.ite (measurableSet_le measurable_const (h.meas _ hy)) ha hb.neg
  have st (y i) : |s y i| ≤ 1 := by
    unfold s selector
    split
    · rw [abs_of_nonneg (ha' i).1]
      exact (ha' i).2
    · rw [abs_neg, abs_of_nonneg (hb' i).1]
      exact (hb' i).2
  have sx := sm _ (hi hx)
  let f y := p+q*y + weighted μ (s x) F y
  let d y := q + weighted μ (s x) D y
  have df (y) (hy : y ∈ U) : HasDerivAt f (d y) y := by
    have lin : HasDerivAt (fun z => p+q*z) q y := by
      simpa using (((hasDerivAt_id' y).const_mul q).const_add p)
    exact lin.add (h.weighted_deriv ho sx (st x) hy)
  have aux (y) (hy : y ∈ Icc a b) :
      weighted μ (s x) F y ≤ ∫ i, A i * max (F y i) 0 + B i * max (-F y i) 0 ∂μ := by
    simp_rw [← selector_eq]
    exact integral_mono (times_sign sx (st x) (h.source _ (hi hy)))
      (times_sign (sm _ (hi hy)) (st y) (h.source _ (hi hy)))
      (selector_le (fun i => (ha' i).1) (fun i => (hb' i).1))
  have hab := hx.1.trans hx.2
  refine ⟨f,d,weighted μ (s x) E, ?_, add_le_add le_rfl (aux _ (left_mem_Icc.mpr hab)),
    add_le_add le_rfl (aux _ (right_mem_Icc.mpr hab)),
    fun y hy => (df _ (hi hy)).continuousAt.continuousWithinAt, ?_⟩
  · simp only [f,weighted,s,selector_eq]
  · intro y hy
    have hy' := interior_subset hy
    have hyu := hi hy'
    have hval := (weighted_bound sx (st x) (h'.target _ hyu)).trans (hk _ hy')
    exact ⟨df _ hyu,(h'.weighted_deriv ho sx (st x) hyu).const_add q, (abs_le.mp hval).1⟩

end
end N18.Interpolation.Chord
