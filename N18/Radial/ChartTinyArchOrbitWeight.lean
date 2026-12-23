import N18.Radial.ChartTinyNativeSafety

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch.Orbit
open Pole Finset 


def share (i j : Fin 3) := ((i.val:ℝ)+j.val)/4

def adjust (a b : ℝ) (i j : Fin 3) :=
  (a+b)/2 + |a-b|/2 * share i j

theorem first_moment (R : Frame) :
    (Phase.x R)^2 ≤ ∑ i : Fin 3, Phase.widths R i * i.val / 2 := by
  rcases Phase.size R with h|h
  · rw [Phase.regular h]
    norm_num [Fin.sum_univ_succ]
    exact le_of_eq (by ring)
  rw [Phase.pole_widths h]
  norm_num [Fin.sum_univ_succ]
  nlinarith [sq_nonneg (Phase.y R)]

theorem share_eq (R S : Frame) :
    Phase.average R S share =
      ((∑ i : Fin 3, Phase.widths R i * i.val / 2) +
       (∑ j : Fin 3, Phase.widths S j * j.val / 2))/2 := by
  have e (i j : Fin 3) : Phase.widths R i * Phase.widths S j * share i j =
      ((Phase.widths R i * i.val / 2) * Phase.widths S j +
        Phase.widths R i * (Phase.widths S j * j.val / 2))/2 := by
    unfold share
    ring
  simp only [Phase.average,e,← Finset.sum_div,Finset.sum_add_distrib,
    ← Finset.mul_sum,Phase.widths_one,mul_one,← Finset.sum_mul,one_mul]

theorem share_bound (R S : Frame) :
    |Phase.x R * Phase.x S| ≤ Phase.average R S share := by
  rw [share_eq]
  rw [abs_le]
  constructor
  · linarith [sq_nonneg (Phase.x R+Phase.x S),
    first_moment R,first_moment S]
  · linarith [sq_nonneg (Phase.x R-Phase.x S),
    first_moment R,first_moment S]

end Arch.Orbit


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
