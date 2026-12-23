import N18.Radial.ChartTinyTrim
import N18.Radial.ChartSymmetry

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Finset Schur Bank Threshold N18.Interpolation.LabelLaw.Ball.Offers


def mark (i : Axis) : Table → ℝ :=
  let k := catalogue i.1
  feature k.straight k.positive k.node i.2

def masses (A : Set Table) := totals tableLaw mark A

theorem mark_nn (i : Axis) (x : Table) : 0 ≤ mark i x := by
  unfold mark feature columnValue
  split
  · exact Node.component_nn (node_valid _) _ _
  · exact le_rfl

theorem mark_int (i : Axis) : Integrable (mark i) tableLaw :=
  column_integrable _ _ (Node.component_int (node_valid _) _)

theorem mark_meas (i : Axis) : Measurable (mark i) := by
  let k := catalogue i.1
  have he : Measurable (fun x : Table => (x.1.2,x.2)) :=
    (measurable_snd.comp measurable_fst).prodMk measurable_snd
  have h : MeasurableSet {x : Table | (x.1.2,x.2) = (k.straight,k.positive)} :=
    he (measurableSet_singleton _)
  exact Measurable.ite h ((k.node.component_meas i.2).comp
    (measurable_fst.comp measurable_fst)) measurable_const

theorem masses_nn (A : Set Table) (i : Axis) : 0 ≤ masses A i :=
  integral_nonneg (mark_nn i)

theorem masses_eq {A : Set Table} (ha : MeasurableSet A) :
    masses A = Bank.components (slices A) :=
  funext fun i => feature_integral ha _ _ (node_valid i.1) i.2

theorem quadratic_eq {ps : List Patch} (hp : ps.all matchPair = true)
    (r : ℝ) {A : Set Table} (ha : MeasurableSet A) :
    quadratic (Bank.both r ps) (masses A) = 2*coupled r ps (slices A) := by
  have h := both_eq r hp (fun _ : Unit => slices A) () ()
  rw [two_mul,masses_eq ha,← show
      applyRates (Bank.both r ps) (Bank.components (slices A)) (Bank.components (slices A)) =
        coupled r ps (slices A) + coupled r ps (slices A) from h]
  simp only [quadratic,applyRates,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- The only possible obstruction left after trimming the table set.
Trimming decreases both size bounds and need not preserve the reflection
invariance of the original northern set. -/
structure Obstruction (K : Rates) (d : Table → ℝ) (A : Set Table) : Prop where
  meas : MeasurableSet A
  size : NorthSize.q (northTag ⁻¹' A) ≤ 27/2000
  mass : uniform.real (northTag ⁻¹' A) ≤ 99/2000
  bad : 2*(∫ x in A, d x ∂tableLaw) < quadratic K (masses A)
  active : ∀ x ∈ A, d x ≤ bill mark (quote K (masses A)) x

theorem by_trim {ps : List Patch} {r : ℝ} {d : Table → ℝ} {K : Rates}
    (hp : ps.all matchPair = true) (hr : r ∈ Icc (0:ℝ) 1)
    (hc : ps.all Patch.check = true)
    (hs : ∀ i j, K i j = K j i) (hu : ∀ i j, Bank.both r ps i j ≤ K i j)
    (hd : Measurable d) (hi : Integrable d tableLaw)
    (test : ∀ A, Obstruction K d A → False)
    {E : Set Frame} (he : Shape E) : meets r ps d E := by
  intro A ha ha'
  by_contra! h
  have hk (i j) := (both_nn hr hc i j).trans (hu i j)
  have cm : quadratic (Bank.both r ps) (masses A) ≤ quadratic K (masses A) :=
    sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hu i j) (masses_nn _ i)) (masses_nn _ j)
  rw [quadratic_eq hp r ha] at cm
  obtain ⟨B,hb,hb',bad,act⟩ := trim_bad mark_nn mark_meas mark_int hk hs hd hi ha
    ((mul_lt_mul_of_pos_left h (show (0:ℝ) < 2 by norm_num)).trans_le cm)
  have sub : northTag ⁻¹' B ⊆ E := ha' ▸ Set.preimage_mono (f := northTag) hb
  refine test B ⟨hb',?_,(measureReal_mono sub).trans he.2.2,bad,act⟩
  exact (setIntegral_mono_set NorthSize.weight_int.integrableOn
    (ae_of_all _ NorthSize.weight_nn) (ae_of_all _ fun _ h => sub h)).trans he.2.1

theorem by_trim_inner {p t : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)
    (ht : t ∈ Icc (0:ℝ) 1) {K : Rates}
    (hs : ∀ i j, K i j = K j i) (hu : ∀ i j, Bank.both (interpolation p) highPairs i j ≤ K i j)
    (test : ∀ A, Obstruction K (required h hq (tilt t ht)) A → False)
    {E : Set Frame} (he : Shape E) : paid h hq ht E :=
  paid_of_meets he.1 (by_trim known_high (parameter_bounds h hq)
    ((Bool.and_eq_true _ _).mp high_check).1 hs hu
    ((demand_covariant h hq).meas _) (demand_integrable h hq _) test he)

theorem by_trim_outer {p t : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200)
    (ht : t ∈ Icc (0:ℝ) 1) {K : Rates}
    (hs : ∀ i j, K i j = K j i) (hu : ∀ i j, Bank.both (Bridge.t p) outerPairs i j ≤ K i j)
    (test : ∀ A, Obstruction K (Bridge.needed h hq (tilt t ht)) A → False)
    {E : Set Frame} (he : Shape E) : Bridge.paid h hq ht E :=
  Bridge.paid_of_meets he.1 (by_trim known_wide (Bridge.bounds h hq)
    ((Bool.and_eq_true _ _).mp outer_check).1 hs hu
    ((Bridge.needed_covariant h hq).meas _) (Bridge.needed_int h hq _) test he)


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
