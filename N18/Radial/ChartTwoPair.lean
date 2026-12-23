import N18.Radial.ChartBalanceSweep

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


structure Pairing (c z t x y : ℝ) : Prop where
  bias : c ∈ Icc (0:ℝ) (7/100)
  height : z ∈ Icc (0:ℝ) 1
  tilt : |t| ≤ 1
  order : y ≤ x
  total : x*(1+c*t)+y*(1-c*t) = 2*c*z

namespace Pairing
variable {c z t x y : ℝ} (p : Pairing c z t x y)
include p

theorem skew : |c*t| ≤ 7/100 := by
  rw [abs_mul,abs_of_nonneg p.bias.1]
  exact (mul_le_of_le_one_right p.bias.1 p.tilt).trans p.bias.2

theorem lower : c*z ≤ x := by
  have e : c*t ≤ 1 := by linarith only [(abs_le.mp p.skew).2]
  linarith only [p.total,mul_le_mul_of_nonneg_right p.order (sub_nonneg.mpr e)]

theorem upper : y ≤ c*z := by
  have e : 0 ≤ 1+c*t := by linarith only [(abs_le.mp p.skew).1]
  linarith only [p.total,mul_le_mul_of_nonneg_right p.order e]

theorem nonneg : 0 ≤ x :=
  (mul_nonneg p.bias.1 p.height.1).trans p.lower

theorem small (h : 0 ≤ y) : x ≤ 1/4 := by
  have e : 93/100 ≤ 1+c*t := by linarith only [(abs_le.mp p.skew).1]
  have f : 0 ≤ 1-c*t := by linarith only [(abs_le.mp p.skew).2]
  have g := (mul_le_of_le_one_right p.bias.1 p.height.2).trans p.bias.2
  linarith only [p.total,mul_le_mul_of_nonneg_left e p.nonneg,mul_nonneg h f,g]

end Pairing
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
