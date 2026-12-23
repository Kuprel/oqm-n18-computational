import N18.Radial.ChartTinyArchSaltSigns

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta

namespace Signed
open Skewed
set_option maxRecDepth 3000
set_option maxHeartbeats 425000

open Finset

def floorAt (k l : Fin 22) (i j : Fin 3) : ℝ :=
  w 0 i * w 0 j - (bend k * j.val/2 + bend l * i.val/2 + max (toll k) (toll l))

def level (R : Frame) := ∑ i : Fin 3, Phase.widths R i * i.val / 2

theorem avg_floor (k l : Fin 22) (R S : Frame) :
    Phase.average R S (floorAt k l) =
      shade 0 R * shade 0 S - (bend k*level S + bend l*level R + max (toll k) (toll l)) := by
  have e (i j : Fin 3) : Phase.widths R i * Phase.widths S j * floorAt k l i j =
      (Phase.widths R i * w 0 i) * (Phase.widths S j * w 0 j) -
      (bend k * (Phase.widths R i * (Phase.widths S j * j.val / 2)) +
       bend l * ((Phase.widths R i * i.val / 2) * Phase.widths S j) +
       max (toll k) (toll l) * (Phase.widths R i * Phase.widths S j)) := by
    unfold floorAt
    ring
  simp only [Phase.average,e,sum_add_distrib,sum_sub_distrib,← mul_sum,
    Phase.widths_one,mul_one]
  unfold shade level
  rw [← sum_mul,← sum_mul,Phase.widths_one,one_mul]

theorem lower_bound {R S : Frame} {k l : Fin 22}
    (hR : Interior R) (hS : Interior S)
    (hr : Phase.x R ≤ edge k) (hs : Phase.x S ≤ edge l) :
    Phase.average R S (floorAt k l) ≤ Phase.x R * Phase.x S := by
  have abs_x (R : Frame) : |Phase.x R| ≤ 1 := by
    rw [← longitude_eq]
    exact Real.abs_cos_le_one _
  rw [avg_floor,curve_eq hR,curve_eq hS]
  refine le_trans ?_ (product k l hr hs (abs_x R) (abs_x S))
  exact sub_le_sub le_rfl (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (Arch.Orbit.first_moment S) (margin k).2.1)
    (mul_le_mul_of_nonneg_left (Arch.Orbit.first_moment R) (margin l).2.1)) le_rfl)

end Signed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
