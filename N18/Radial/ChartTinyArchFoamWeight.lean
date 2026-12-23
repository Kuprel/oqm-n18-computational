import N18.Radial.ChartTinyArchShadeRows
import N18.Radial.ChartTinyDeltaFoam

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Bank Mesh Phase Schur N18.Interpolation.LabelLaw.Ball.Offers


namespace Arch
open Pole N18.Radial.TinyNative.Delta


namespace Skewed
open Finset

theorem amount_nn (s z : ℚ) : 0 ≤ Foam.amount s z :=
  le_min (by norm_num) (mul_nonneg (le_max_left ..) (le_max_left ..))

theorem amount_mono (s : ℚ) {l u : ℚ} (h : l ≤ u) : Foam.amount s l ≤ Foam.amount s u :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_left (max_le_max le_rfl
    (sub_le_sub_right h _)) (le_max_left ..))

theorem weight_ok {r : ℚ} (hr : 0 ≤ r) (j : Fin 3) : Foam.weight r j ∈ Icc (0:ℚ) 1 := by
  have hd : 1 ≤ (1+r)^2 := by nlinarith
  have h₁ : (0:ℚ) ≤ 1/(1+r)^2 := by positivity
  have h₂ : (1:ℚ)/(1+r)^2 ≤ 1 := div_le_self (by norm_num) hd
  rw [one_div] at h₁ h₂
  fin_cases j <;> norm_num [Foam.weight]
  constructor <;> linarith

def w (r : ℚ) (i : Fin 3) : ℝ := Foam.weight r i

theorem limit {r : ℚ} {x : ℝ} (hr : 0 ≤ r) (hx : (r:ℝ) ≤ x) :
    (1-x^2)^2 * w r 0 + 2*(1-x^2)*x^2 * w r 1 + (x^2)^2 * w r 2 ≤ x := by
  have h : (0:ℝ) ≤ r := by exact_mod_cast hr
  have m := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx)
    (show (0:ℝ) ≤ 2+x+r by linarith only [h,hx])) (sq_nonneg (1-x))
  norm_num [w,Foam.weight]
  field_simp
  nlinarith only [m]

def shade (r : ℚ) (R : Frame) := ∑ i : Fin 3, Phase.widths R i * w r i

theorem shade_nn {r : ℚ} (hr : 0 ≤ r) (R : Frame) : 0 ≤ shade r R :=
  Finset.sum_nonneg fun j _ => mul_nonneg (Phase.width_nn R j) (Rat.cast_nonneg.mpr (weight_ok hr j).1)

theorem shade_le {R : Frame} {r : ℚ} (h : Interior R)
    (hr : 0 ≤ r) (hx : (r:ℝ) ≤ - Phase.x R) : shade r R ≤ - Phase.x R := by
  have u : Phase.x R^2 + Phase.y R^2 = 1 := by
    have hh := abs_lt.mp (show |zed R| < 1 from h.height.2)
    have ha : 0 < 1-zed R^2 := by nlinarith only [mul_pos (sub_pos.mpr hh.1) (sub_pos.mpr hh.2)]
    have e : east R ^ 2 + north R ^ 2 = 1-zed R ^ 2 := by linarith only [sq_sample R]
    rw [Phase.x,Phase.y,mul_pow,mul_pow,← mul_add,e,Phase.slope,div_pow,
      Real.sq_sqrt ha.le,div_mul_cancel₀ _ ha.ne']
    split <;> norm_num
  rw [shade,Phase.regular u]
  convert limit hr hx using 1
  norm_num [Fin.sum_univ_succ]
  ring

end Skewed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
