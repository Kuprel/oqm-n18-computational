import N18.Radial.ChartTinyArchOrbitWeight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Orbit
open Pole Finset 


theorem avg_eq (R S : Frame) (a b : ℝ) :
    Phase.average R S (adjust a b) =
      (a+b)/2 + |a-b|/2 * Phase.average R S share := by
  have e (i j : Fin 3) :
      Phase.widths R i * Phase.widths S j * adjust a b i j =
      (a+b)/2 * (Phase.widths R i * Phase.widths S j) +
      |a-b|/2 * (Phase.widths R i * Phase.widths S j * share i j) := by
    unfold adjust
    ring
  simp only [Phase.average,e,sum_add_distrib,← mul_sum,Phase.widths_one,mul_one]

theorem side_le (R S : Frame) (a b : ℝ) :
    Phase.tensor R S (fun i j => if i.1 = j.1 then a else b) ≤
      Phase.tensor R S (fun i j => adjust a b i.2 j.2) := by
  rw [Phase.tensor_left R S (fun s t => if s = t then a else b),
    Phase.tensor_right R S (adjust a b),avg_eq]
  have e := (le_abs_self ((a-b)*(Phase.x R * Phase.x S))).trans
    ((abs_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (share_bound R S) (abs_nonneg (a-b))))
  simp [Phase.sideWeight]
  linarith only [e]

theorem tensor_le (R S : Frame) (a b : ℝ) (u : Fin 3 → Fin 3 → ℝ) :
    Phase.tensor R S (fun i j => (if i.1 = j.1 then a else b) + u i.2 j.2) ≤
      Phase.tensor R S (fun i j => adjust (a+u i.2 j.2) (b+u i.2 j.2) i.2 j.2) := by
  have e (t : ℝ) (i j : Fin 3) : adjust (a+t) (b+t) i j = adjust a b i j + t := by
    rw [adjust,adjust,show a+t-(b+t) = a-b by ring]
    ring
  simp_rw [e]
  rw [Phase.tensor_add,Phase.tensor_add]
  exact add_le_add (side_le R S a b) le_rfl

end Arch.Orbit


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
