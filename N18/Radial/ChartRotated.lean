import N18.Radial.ChartDistance

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Distance


structure Rotation where
  u : ℝ
  h : ℝ
  unit : u^2+h^2 = 1

def rotate (S : Rotation) (a p : ℝ) : Direction where
  x := S.h*sin a-S.u*cos a*cos p
  y := cos a*sin p
  z := S.u*sin a+S.h*cos a*cos p
  unit := by
    linear_combination (sin a^2+(cos a*cos p)^2)*S.unit + Real.sin_sq_add_cos_sq a +
      (cos a)^2 * Real.sin_sq_add_cos_sq p

theorem spatial (S : Rotation) (a b p q : ℝ) :
    ‖vec (rotate S a p)-vec (rotate S b q)‖^2 =
      2-2*cos (a-b)+cos a*cos b*(2-2*cos (p-q)) := by
  rw [norm_sq,Real.cos_sub,Real.cos_sub]
  simp only [dot,rotate]
  linear_combination -2*(sin a*sin b+cos a*cos p*cos b*cos q)*S.unit

theorem temporal (S T : Rotation) (a p : ℝ) :
    ‖vec (rotate S a p)-vec (rotate T a p)‖^2 ≤ (S.u-T.u)^2+(S.h-T.h)^2 := by
  rw [components]
  simp only [rotate]
  have e : sin a^2+(cos a*cos p)^2 ≤ 1 := by
    have f : cos p^2 ≤ 1 := by linarith only [Real.sin_sq_add_cos_sq p,sq_nonneg (sin p)]
    rw [mul_pow]
    linarith only [Real.sin_sq_add_cos_sq a,mul_le_of_le_one_right (sq_nonneg (cos a)) f]
  linarith only [mul_le_of_le_one_right (add_nonneg (sq_nonneg (S.u-T.u)) (sq_nonneg (S.h-T.h))) e]

theorem spatial_bound (S : Rotation) {a b p q l r : ℝ} (h : 0 ≤ cos a*cos b)
    (hl : cos a*cos b ≤ l^2) (hr : 0 ≤ r) (hb : (a-b)^2+(l*(p-q))^2 ≤ r^2) :
    ‖vec (rotate S a p)-vec (rotate S b q)‖ ≤ r := by
  apply (sq_le_sq₀ (norm_nonneg _) hr).mp
  rw [spatial]
  have x : 2-2*cos (a-b) ≤ (a-b)^2 := by linarith only [Real.one_sub_sq_div_two_le_cos (x:=a-b)]
  have y : 2-2*cos (p-q) ≤ (p-q)^2 := by linarith only [Real.one_sub_sq_div_two_le_cos (x:=p-q)]
  rw [mul_pow] at hb
  exact (add_le_add x ((mul_le_mul_of_nonneg_left y h).trans
    (mul_le_mul_of_nonneg_right hl (sq_nonneg _)))).trans hb

end Distance
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
