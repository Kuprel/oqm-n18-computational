import N18.Radial.ChartSpinSplit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


variable (h : D.Narrow) {z : Point} (hz : z ∈ cube Pair)

include h hz

theorem denom_low : 93/100 ≤ (D.denom a).val z := by
  have u : |sign a * D.c.val z * D.t.val z| ≤ 7/100 := by
    rw [abs_mul,abs_mul,show |sign a| = 1 by cases a <;> simp [sign],one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans (h _ hz)
  rw [denom_eq]
  linarith only [(abs_le.mp u).1]

theorem root_low : 93/100 ≤ D.root.val z^2 := by
  rw [D.root_square h.good hz]
  have b := pow_le_pow_left₀ (abs_nonneg _) (h _ hz) 2
  rw [sq_abs] at b
  linarith only [b]

theorem coeffC_le : |D.coeffC a z| ≤ 100/93 := by
  have r := D.root_pos h.good hz
  have t := D.denom_pos a h.good hz
  have e : D.coeffC a z = (D.H a).val z / D.root.val z^2 := by
    rw [coeffC,H_fraction]
    field_simp
  rw [e,abs_div,abs_of_pos (pow_pos r 2),div_le_iff₀ (pow_pos r 2)]
  have k : |(D.H a).val z| ≤ 1 := by
    nlinarith only [D.unit a h.good hz,sq_abs ((D.H a).val z),sq_nonneg ((D.U a).val z)]
  linarith only [D.root_low h hz,k]

theorem coeffT_le : |D.coeffT a z| ≤ 100/93 := by
  rw [coeffT,abs_div,abs_of_pos (D.root_pos h.good hz),abs_of_pos (D.denom_pos a h.good hz),
    div_le_iff₀ (D.denom_pos a h.good hz)]
  have k : D.root.val z ≤ 1 := by
    nlinarith only [D.root_square h.good hz,sq_nonneg (D.c.val z)]
  linarith only [D.denom_low a h hz,k]

theorem speed_le (v w : Point) :
    |linear (D.speed a z) (w-v)| ≤
      (|D.c.val w-D.c.val v|+|D.θ.val w-D.θ.val v|)*100/93 := by
  rw [linear_speed]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_right (D.coeffC_le a h hz) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right (D.coeffT_le a h hz) (abs_nonneg _)))
  exact le_of_eq (by ring)

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
