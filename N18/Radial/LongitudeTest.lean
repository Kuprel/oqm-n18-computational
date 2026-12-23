import N18.Radial.LongitudeCost

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section


open Threshold

namespace Offers
variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 53/100)

def tested : Prop :=
  ∀ (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (w : Threshold.Even),
    let d := required h hq (tilt t ht)
    let E := region d w
    cost (interpolation p) highPairs (coordinates E) d ≤ ∫ R in E, d (northTag R) ∂uniform

theorem tested_iff : Cuts h hq ↔ tested h hq := by
  rw [reduced_iff]
  unfold reduced tested
  refine forall_congr' fun t => forall_congr' fun ht => forall_congr' fun w => ?_
  have hd := demand_covariant h hq
  have hm := region_meas (hd.meas (tilt t ht)) w
  exact iff_of_eq (congrArg (fun x => x ≤ _) (cost_eq p _ hm (region_flip hd t ht w)))

theorem projective_of_tested (ht : tested h hq) : Quantum.ProjectiveOneBit p :=
  projective_of_cuts h hq ((tested_iff h hq).mpr ht)

end Offers

namespace Bridge
open N18.Interpolation.LabelLaw.Ball.Offers
variable {p : ℝ} (h : 1/2 ≤ p) (hq : p ≤ 107/200)

def tested : Prop :=
  ∀ (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (w : Threshold.Even),
    let d := needed h hq (tilt s hs)
    let E := region d w
    cost (t p) outerPairs (coordinates E) d ≤ ∫ R in E, d (northTag R) ∂uniform

theorem tested_iff : Cuts h hq ↔ tested h hq := by
  rw [reduced_iff]
  unfold reduced tested
  refine forall_congr' fun s => forall_congr' fun hs => forall_congr' fun w => ?_
  have hd := needed_covariant h hq
  have hm := region_meas (hd.meas (tilt s hs)) w
  exact iff_of_eq (congrArg (fun x => x ≤ _) (cost_eq p _ hm (region_flip hd s hs w)))

theorem projective_of_tested (ht : tested h hq) : Quantum.ProjectiveOneBit p :=
  projective_of_cuts h hq ((tested_iff h hq).mpr ht)

end Bridge
end
end N18.Interpolation.LabelLaw.Ball
