import N18.Radial.JointColumns

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Offers
open Phase Finset

/-- The interpolation functions are nonnegative and have certified integral bounds. -/
structure Weights (K : Type) where
  f : K → Table → ℝ
  upper : K → ℝ
  pos : ∀ i, 0 < upper i
  int : ∀ i, Integrable (f i) tableLaw
  nn : ∀ i x, 0 ≤ f i x
  capacity : ∀ i, (∫ x, f i x ∂tableLaw) ≤ upper i

namespace Weights
variable {K : Type} [Fintype K] (W : Weights K)

def fraction (A : Set Table) (i : K) := (∫ x in A, W.f i x ∂tableLaw) / W.upper i

def evaluate (v : K → ℝ) (x : Table) :=
  ∑ i, W.f i x * (v i / W.upper i)

omit [Fintype K] in
theorem range (A : Set Table) (i : K) : W.fraction A i ∈ Icc (0:ℝ) 1 := by
  unfold fraction
  refine ⟨div_nonneg (integral_nonneg (W.nn i)) (W.pos i).le,(div_le_one (W.pos i)).mpr ?_⟩
  exact (setIntegral_le_integral (W.int i) (ae_of_all _ (W.nn i))).trans (W.capacity i)

theorem evaluate_int (v : K → ℝ) : Integrable (W.evaluate v) tableLaw := by
  unfold evaluate
  exact integrable_finsetSum _ fun i _ => (W.int i).mul_const _

theorem sum_eq (v : K → ℝ) (A : Set Table) :
    (∑ i, W.fraction A i * v i) = ∫ x in A, W.evaluate v x ∂tableLaw := by
  unfold evaluate fraction
  rw [integral_finsetSum _ fun i _ => ((W.int i).mul_const _).integrableOn]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_mul_const]
  ring

theorem under {v : K → ℝ} {d : Table → ℝ} (hd : Integrable d tableLaw)
    (h : ∀ x, W.evaluate v x ≤ d x) (A : Set Table) :
    ∑ i, W.fraction A i * v i ≤ ∫ x in A, d x ∂tableLaw := by
  rw [W.sum_eq]
  exact integral_mono (W.evaluate_int v).integrableOn hd.integrableOn h

theorem over {v : K → ℝ} {d : Table → ℝ} (hd : Integrable d tableLaw)
    (h : ∀ x, d x ≤ W.evaluate v x) (A : Set Table) :
    (∫ x in A, d x ∂tableLaw) ≤ ∑ i, W.fraction A i * v i := by
  rw [W.sum_eq]
  exact integral_mono hd.integrableOn (W.evaluate_int v).integrableOn h

theorem complement {v : K → ℝ} {d : Table → ℝ} (hd : Integrable d tableLaw)
    (h : ∀ x, d x ≤ W.evaluate v x) (hv : ∀ i, 0 ≤ v i)
    {A : Set Table} (ha : MeasurableSet A) :
    (∫ x in Aᶜ, d x ∂tableLaw) ≤ ∑ i, (1-W.fraction A i) * v i := by
  refine (W.over hd h Aᶜ).trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (hv i))
  rw [le_sub_iff_add_le,add_comm,fraction,fraction,← add_div,integral_add_compl ha (W.int i)]
  exact (div_le_one (W.pos i)).mpr (W.capacity i)

theorem dominate {H : K → Slices}
    (h : ∀ s b (q : Node), q.valid = true → ∀ i x,
      feature s b q i x ≤ W.evaluate (fun j => H j s b q i) x)
    {A : Set Table} (ha : MeasurableSet A) : major A (aggregate H (W.fraction A)) := by
  intro s b q hq i
  rw [← feature_integral ha s b hq i]
  exact W.over (column_integrable _ _ (Node.component_int hq i)) (h s b q hq i) A

end Weights
end Offers
end
end N18.Interpolation.LabelLaw.Ball
