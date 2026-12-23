import N18.Radial.ChartTinyArchLever
import N18.Radial.ChartTinyDeltaGlint

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Glow
open TinyNative.Delta.Glint Fixed Fixed.Interval


theorem tune_pos (v : Weights) : 0 < Glint.tune v :=
  lt_of_lt_of_le (by norm_num) (le_max_left _ _)

theorem weight_pos (r : Factor) (q : ℚ) (hq : 0 < q) (j : Fin 3) :
    0 < Glint.weight r q j := by
  unfold Glint.weight
  split <;> positivity

theorem shift_le (r : Factor) (q : ℚ) :
    real (Glint.shift r q).lo ≤ real r.lo - real r.hi/q := by
  have hh : rat (Glint.shift r q).lo ≤ rat r.lo - rat r.hi/q := by
    simp only [Glint.shift,rat,Int.cast_add,add_div]
    have h : ((((-(r.hi:ℚ))/q).floor:ℤ):ℚ) ≤ -(r.hi:ℚ)/q := Int.floor_le _
    rw [sub_eq_add_neg,div_right_comm (r.hi:ℚ) _ q,← neg_div,← neg_div]
    exact add_le_add_right (div_le_div_of_nonneg_right h Fleet.radix_q.le) _
  rw [← rat_eq,← rat_eq,← rat_eq,← Rat.cast_div,← Rat.cast_sub]
  exact Rat.cast_le.mpr hh

theorem middle {x l u d z q : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : 0 ≤ z) (hq : 0 < q)
    (hd : d ≤ l-u/q) (hl : l*z ≤ 1-x) (hu : 1-x ≤ u*z) :
    (1-x)*x ≤ (q/2)*((1-d*z)^2/2) := by
  have hn := div_nonneg (sub_nonneg.mpr hx.2) hq.le
  have hs : x+(1-x)/q ≤ 1-d*z := by
    have t := mul_le_mul_of_nonneg_right hd hz
    rw [sub_mul,div_mul_eq_mul_div] at t
    linarith only [t,hl,div_le_div_of_nonneg_right hu hq.le]
  calc
    _ ≤ (q/2)*((x+(1-x)/q)^2/2) := by
      field_simp
      nlinarith only [sq_nonneg (q*x-(1-x))]
    _ ≤ _ := by
      gcongr
      exact add_nonneg hx.1 hn

theorem nonnegative (r : Factor) (q : ℚ) (j : Fin 3) (y : ℝ) :
    0 ≤ periodic (Glint.source r q j) (Glint.index r j) y := by
  fin_cases j <;> cases e : r.use <;>
    simp [periodic,Glint.source,Glint.index,Glint.special,e,Glint.shift,signal,wave] <;> positivity

end Glow
end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
