import N18.Radial.ChartTinyArchSaltMargin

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

theorem one_side {x y : ℝ} (k : Fin 22) (ha : 0 ≤ x) (hx : x ≤ edge k)
    (hy : |y| ≤ 1) :
    curve x * curve y - x*y ≤ bend k * y^2 + toll k := by
  have hx' : curve x ≤ 3/2 * (edge k)^2 := (curve_sq x).trans <|
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hx 2) (by norm_num)
  have h₁ := mul_le_mul hx' (curve_le y) (curve_nn hy) (by positivity)
  have h₃ := (mul_le_mul_of_nonneg_left (neg_le_abs y) ha).trans
    (mul_le_mul_of_nonneg_right hx (abs_nonneg y))
  have e := young k |y|
  rw [factor,sq_abs] at e
  linarith only [h₁,h₃,e]

theorem product {x y : ℝ} (k l : Fin 22) (hx : x ≤ edge k) (hy : y ≤ edge l)
    (h₁ : |x| ≤ 1) (h₂ : |y| ≤ 1) :
    curve x * curve y - (bend k * y^2 + bend l * x^2 + max (toll k) (toll l)) ≤ x*y := by
  have a := margin k
  have b := margin l
  have u := mul_nonneg a.2.1 (sq_nonneg y)
  have v := mul_nonneg b.2.1 (sq_nonneg x)
  have h := le_max_left (toll k) (toll l)
  rcases le_total 0 x with e|e
  · linarith only [one_side k e hx h₂,v,h]
  rcases le_total 0 y with f|f
  · linarith only [one_side l f hy h₁,u,le_max_right (toll k) (toll l)]
  have g := mul_le_mul (curve_le x) (curve_le y) (curve_nn h₂) (abs_nonneg x)
  rw [abs_of_nonpos e,abs_of_nonpos f,neg_mul_neg] at g
  linarith only [g,a.2.2.2.1,u,v,h]

theorem curve_eq {R : Frame} (h : Interior R) : shade 0 R = curve (Phase.x R) := by
  have u : Phase.x R^2 + Phase.y R^2 = 1 := by
    have hh := abs_lt.mp (show |zed R| < 1 from h.height.2)
    have ha : 0 < 1-zed R^2 := by nlinarith only [mul_pos (sub_pos.mpr hh.1) (sub_pos.mpr hh.2)]
    have e : east R ^ 2 + north R ^ 2 = 1-zed R ^ 2 := by linarith only [sq_sample R]
    rw [Phase.x,Phase.y,mul_pow,mul_pow,← mul_add,e,Phase.slope,div_pow,
      Real.sq_sqrt ha.le,div_mul_cancel₀ _ ha.ne']
    split <;> norm_num
  rw [shade,Phase.regular u]
  norm_num [Fin.sum_univ_succ,w,Foam.weight,curve]
  ring

end Signed

end Arch


end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
