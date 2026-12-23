import N18.Radial.NorthChoice

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


namespace Offers

/-- Evaluate the objective on the four types of labels. -/
def score (E : Set Frame) (f : Table → ℝ) : ℝ :=
  (∫ R in E, f (northTag R) ∂uniform) +
    (∫ R, max 0 (f (tag false true R)) ∂uniform) +
    ((∫ R, max 0 (f (tag true false R)) ∂uniform) +
     (∫ R, max 0 (f (tag false false R)) ∂uniform))

theorem four {f : Table → ℝ} (hf : Integrable f tableLaw) :
    (∫ x, f x ∂tableLaw) =
      (∫ R, f (northTag R) ∂uniform) +
      (∫ R, f (tag false true R) ∂uniform) +
      ((∫ R, f (tag true false R) ∂uniform) +
       (∫ R, f (tag false false R) ∂uniform)) := by
  unfold tableLaw at hf ⊢
  obtain ⟨ha,hb⟩ := integrable_both.mp hf
  rw [integral_both hf, integral_add ha hb, integral_both ha,integral_both hb,
    integral_add (integrable_both.mp ha).1 (integrable_both.mp ha).2,
    integral_add (integrable_both.mp hb).1 (integrable_both.mp hb).2]
  rfl

theorem best_score {E : Set Frame} (hE : MeasurableSet E) {f : Table → ℝ}
    (hf : Integrable f tableLaw) :
    (∫ x, best E f x ∂tableLaw) = score E f := by
  rw [four (best_integrable hE hf),score,← integral_indicator hE]
  rfl

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)

def excess (u : Direction) (E : Set Frame) (x : Table) : ℝ :=
  charge p E x - demand h (lt_of_le_of_lt hq (by norm_num : (53/100:ℝ) < 1)) u x

theorem demand_integrable (u : Direction) :
    Integrable (demand h (lt_of_le_of_lt hq (by norm_num : (53/100:ℝ) < 1)) u) tableLaw :=
  (split_integrable (prep_int h _ u true)).add (split_integrable (prep_int h _ u false))

theorem excess_int (u : Direction) (E : Set Frame) :
    Integrable (excess h hq u E) tableLaw :=
  (charge_int h hq E).sub (demand_integrable h hq u)

theorem excess_le (u : Direction) {A : Set Table} (hA : MeasurableSet A) :
    ((∫ x in A ×ˢ A, plan p x ∂reference) ≤
      ∫ x in A, demand h (lt_of_le_of_lt hq (by norm_num : (53/100:ℝ) < 1)) u x ∂tableLaw) ↔
    (∫ x in A, excess h hq u (northTag ⁻¹' A) x ∂tableLaw) ≤ 0 := by
  unfold excess
  rw [trapped_eq h hq hA,integral_sub (charge_int h hq _).integrableOn
    (demand_integrable h hq u).integrableOn,sub_nonpos]

def NorthCuts : Prop :=
  ∀ u, ∀ E : Set Frame, MeasurableSet E → score E (excess h hq u E) ≤ 0

theorem north_iff : Cuts h hq ↔ NorthCuts h hq := by
  constructor
  · intro c u E hE
    have hi := excess_int h hq u E
    obtain ⟨A,hA,he,ha⟩ := best_attained hE hi
    have r := (excess_le h hq u hA).mp (c u A hA)
    rw [he,ha,best_score hE hi] at r
    exact r
  · intro c u A hA
    have hm : MeasurableSet (northTag ⁻¹' A) := (tag_meas true true) hA
    have hi := excess_int h hq u (northTag ⁻¹' A)
    rw [excess_le h hq u hA]
    refine (best_bound hA hi).trans ?_
    rw [best_score hm hi]
    exact c u _ hm

theorem projective_of_north (hc : NorthCuts h hq) : Quantum.ProjectiveOneBit p :=
  projective_of_cuts h hq ((north_iff h hq).mpr hc)

end Offers

end
end N18.Interpolation.LabelLaw.Ball
