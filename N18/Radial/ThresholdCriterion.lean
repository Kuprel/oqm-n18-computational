import N18.Radial.ThresholdTest

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


open Threshold

namespace Offers

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)
include h hq in
theorem waves : HasWaves (plan p) :=
  (HasWaves.patches true low_check small_grid).mix
    (HasWaves.patches false high_check large_grid)
    (parameter_bounds h hq).1 (parameter_bounds h hq).2

def tests : Prop :=
  ∀ (u : Direction) (v : Vector9),
    let E := northSet (required h hq u) (demand_integrable h hq u) v
    budget p (Node.coord E) (required h hq u) ≤
      ∫ R in E, required h hq u (northTag R) ∂uniform

theorem tests_iff : Cuts h hq ↔ tests h hq := by
  constructor
  · intro hc u v
    exact (budgets_iff h hq).mp hc u _ (northSet_meas _ _ v)
  · intro ht u
    refine threshold_test (waves h hq) (demand_integrable h hq u) ?_
    intro v C hC he
    rw [excess_le h hq u hC]
    have hi := excess_int h hq u (northTag ⁻¹' C)
    refine (best_bound hC hi).trans ?_
    have hm : MeasurableSet (northTag ⁻¹' C) := (tag_meas true true) hC
    rw [best_score hm hi,budget_eq,sub_nonpos,he]
    exact ht u v

theorem projective_of_tests (ht : tests h hq) : Quantum.ProjectiveOneBit p :=
  projective_of_cuts h hq ((tests_iff h hq).mpr ht)

end Offers

namespace Bridge
open N18.Interpolation.LabelLaw.Ball.Offers

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200)
include h hq in
theorem waves : HasWaves (plan p) :=
  (HasWaves.patches true low_check small_grid).mix
    (HasWaves.patches false outer_check outer_grid)
    (bounds h hq).1 (bounds h hq).2

def tests : Prop :=
  ∀ (u : Direction) (v : Vector9),
    let E := northSet (needed h hq u) (needed_int h hq u) v
    budget p (Node.coord E) (needed h hq u) ≤
      ∫ R in E, needed h hq u (northTag R) ∂uniform

theorem tests_iff : Cuts h hq ↔ tests h hq := by
  constructor
  · intro hc u v
    exact (budgets_iff h hq).mp hc u _ (northSet_meas _ _ v)
  · intro ht u
    refine threshold_test (waves h hq) (needed_int h hq u) ?_
    intro v C hC he
    rw [excess_le h hq u hC]
    have hi := excess_int h hq u (northTag ⁻¹' C)
    refine (best_bound hC hi).trans ?_
    have hm : MeasurableSet (northTag ⁻¹' C) := (tag_meas true true) hC
    rw [best_score hm hi,budget_eq,sub_nonpos,he]
    exact ht u v

theorem projective_of_tests (ht : tests h hq) : Quantum.ProjectiveOneBit p :=
  projective_of_cuts h hq ((tests_iff h hq).mpr ht)

end Bridge

end
end N18.Interpolation.LabelLaw.Ball
