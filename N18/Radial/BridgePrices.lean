import N18.Radial.BridgePlan
import N18.Radial.WaveCriterion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Bridge
open N18.Interpolation.LabelLaw.Ball.Offers

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2000000 in
theorem outer_grid : outerPairs.all fits = true := by decide +kernel

def quoteAt (p : ℝ) (M : Moments) (x : Table) :=
  blend (t p) (price true M lowPairs x) (price false M outerPairs x)

def selfPrice (p : ℝ) (M : Moments) :=
  blend (t p) (quadratic true M lowPairs) (quadratic false M outerPairs)

def rest (p : ℝ) (M : Moments) (d : Table → ℝ) (s b : Bool) :=
  ∫ S, max 0 (quoteAt p M (tag s b S) - d (tag s b S)) ∂uniform

def budget (p : ℝ) (M : Moments) (d : Table → ℝ) :=
  selfPrice p M + rest p M d false true +
    (rest p M d true false + rest p M d false false)

theorem budget_congr (p : ℝ) (d : Table → ℝ) {M N : Moments} (h : supported M N) :
    budget p M d = budget p N d := by
  simp only [budget,rest,quoteAt,selfPrice,price_congr small_grid true h,
    price_congr outer_grid false h,quadratic_congr small_grid true h,quadratic_congr outer_grid false h]

theorem charge_eq (p : ℝ) (E : Set Frame) (x : Table) :
    (∫ R in E, plan p (northTag R,x) ∂uniform) = quoteAt p (Node.coord E) x := by
  obtain ⟨ia,ea⟩ := sum_price true (ps := lowPairs) ((Bool.and_eq_true _ _).mp low_check).1 x E
  obtain ⟨ib,eb⟩ := sum_price false (ps := outerPairs) ((Bool.and_eq_true _ _).mp outer_check).1 x E
  unfold quoteAt plan left right blend
  rw [integral_add (ia.const_mul _).integrableOn (ib.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,ea,eb]

theorem self_eq (p : ℝ) (E : Set Frame) :
    (∫ S in E, quoteAt p (Node.coord E) (northTag S) ∂uniform) =
      selfPrice p (Node.coord E) := by
  obtain ⟨ia,ea⟩ := quad_price true (ps := lowPairs) ((Bool.and_eq_true _ _).mp low_check).1 E
  obtain ⟨ib,eb⟩ := quad_price false (ps := outerPairs) ((Bool.and_eq_true _ _).mp outer_check).1 E
  unfold quoteAt selfPrice blend
  rw [integral_add (ia.const_mul _).integrableOn (ib.const_mul _).integrableOn,
    integral_const_mul,integral_const_mul,ea,eb]

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200)
include h hq in
theorem joint_int :
    Integrable (fun y => plan p (toPair y)) (uniform.prod tableLaw) := by
  have hi := (plan_law h hq).1
  rw [reference_eq] at hi
  exact hi.comp_measurable toPair_meas

include h hq in
theorem quote_int (E : Set Frame) :
    Integrable (quoteAt p (Node.coord E)) tableLaw := by
  have hi := (joint_int h hq).integrableOn (s := E ×ˢ (univ : Set Table))
  rw [IntegrableOn,← Measure.prod_restrict,Measure.restrict_univ] at hi
  convert hi.integral_prod_right using 1
  funext x
  exact (charge_eq p E x).symm

include h hq in
theorem trapped_eq {A : Set Table} (hA : MeasurableSet A) :
    (∫ x in A ×ˢ A, plan p x ∂reference) =
    ∫ x in A, quoteAt p (Node.coord (northTag ⁻¹' A)) x ∂tableLaw := by
  have hi := (plan_law h hq).1
  rw [reference_eq] at hi
  have hf := (joint_int h hq).integrableOn (s := (northTag ⁻¹' A) ×ˢ A)
  rw [IntegrableOn,← Measure.prod_restrict] at hf
  rw [reference_eq,setIntegral_map (hA.prod hA) hi.aestronglyMeasurable
    toPair_meas.aemeasurable]
  change (∫ y in (northTag ⁻¹' A) ×ˢ A, plan p (toPair y) ∂uniform.prod tableLaw) = _
  rw [← Measure.prod_restrict,integral_prod_symm _ hf]
  exact integral_congr_ae (ae_of_all _ (charge_eq p (northTag ⁻¹' A)))

end Bridge

end
end N18.Interpolation.LabelLaw.Ball
