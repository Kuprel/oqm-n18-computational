import N18.Radial.ThresholdOrient
import N18.Radial.ThresholdDemand
import N18.Radial.ThresholdRegional

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


open Threshold

namespace Offers

variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)

theorem demand_covariant : Covariant (required h hq) where
  meas u := demand_meas h _ u
  reverse u := funext (neg_demand h _ u)
  transport a x := a.inside h _ x

def reduced : Prop :=
  ∀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : Threshold.Even),
    let d := required h hq (tilt t ht)
    let E := region d w
    budget p (Node.coord E) d ≤ ∫ R in E, d (northTag R) ∂uniform

theorem reduced_iff : Cuts h hq ↔ reduced h hq := by
  constructor
  · intro hc t ht w
    exact (budgets_iff h hq).mp hc _ _ (region_meas ((demand_covariant h hq).meas _) w)
  · intro ht
    refine even_test (waves h hq) (fun _ a => a.innerPlan p)
      (demand_covariant h hq) (demand_integrable h hq) ?_
    intro t hu w C hC he
    let u := tilt t hu
    rw [excess_le h hq u hC]
    have hi := excess_int h hq u (northTag ⁻¹' C)
    have hm : MeasurableSet (northTag ⁻¹' C) := (tag_meas true true) hC
    refine (best_bound hC hi).trans ?_
    rw [best_score hm hi,budget_eq,sub_nonpos,he]
    exact ht t hu w

theorem projective_of_reduced (hr : reduced h hq) : Quantum.ProjectiveOneBit p :=
  projective_of_cuts h hq ((reduced_iff h hq).mpr hr)

end Offers

namespace Bridge
open N18.Interpolation.LabelLaw.Ball.Offers
variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200)

theorem needed_covariant : Covariant (needed h hq) where
  meas u := bridge_meas h hq u
  reverse u := funext (neg_needed h hq u)
  transport a x := a.outside h hq x

def reduced : Prop :=
  ∀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : Threshold.Even),
    let d := needed h hq (tilt t ht)
    let E := region d w
    budget p (Node.coord E) d ≤ ∫ R in E, d (northTag R) ∂uniform

theorem reduced_iff : Cuts h hq ↔ reduced h hq := by
  constructor
  · intro hc t ht w
    exact (budgets_iff h hq).mp hc _ _ (region_meas ((needed_covariant h hq).meas _) w)
  · intro ht
    refine even_test (waves h hq) (fun _ a => a.outerPlan p)
      (needed_covariant h hq) (needed_int h hq) ?_
    intro t hu w C hC he
    let u := tilt t hu
    rw [excess_le h hq u hC]
    have hi := excess_int h hq u (northTag ⁻¹' C)
    have hm : MeasurableSet (northTag ⁻¹' C) := (tag_meas true true) hC
    refine (best_bound hC hi).trans ?_
    rw [best_score hm hi,budget_eq,sub_nonpos,he]
    exact ht t hu w

theorem projective_of_reduced (hr : reduced h hq) : Quantum.ProjectiveOneBit p :=
  projective_of_cuts h hq ((reduced_iff h hq).mpr hr)

end Bridge

end
end N18.Interpolation.LabelLaw.Ball
