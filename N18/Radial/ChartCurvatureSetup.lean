import N18.Radial.ChartCurvatureMotion

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Real

def rho (c : ℝ) := √(1-c^2)
def den (a : Bool) (c y : ℝ) := 1 + sign a*c*sin y
def H (a : Bool) (c y : ℝ) := (c + sign a*sin y)/den a c y
def W (a : Bool) (c y : ℝ) := rho c*cos y/den a c y

def speed (a tilt : Bool) (c y : ℝ) :=
  if tilt then sign a*rho c/den a c y else cos y/(rho c*den a c y)

def accel (a tilt : Bool) (c y : ℝ) :=
  if tilt then -(rho c*c*cos y)/(den a c y)^2
  else speed a false c y * (c/(rho c)^2 - sign a*sin y/den a c y)

def weight (a tilt : Bool) (d c y : ℝ) (b : Bool) : Two :=
  if b then ⟨c/d+sign a*c*sin y,if tilt then sign a*c*cos y else 1/d+sign a*sin y,
    if tilt then -(sign a*c*sin y) else 0⟩
  else ⟨1-c/d,if tilt then 0 else -(1/d),0⟩

def track (a tilt : Bool) (d c y : ℝ) : State :=
  ⟨H a c y,W a c y,sign a,speed a tilt c y,accel a tilt c y,weight a tilt d c y⟩

variable (a tilt : Bool) (d : ℝ) {c : ℝ} (hc : |c| < 1) (y : ℝ)
include hc

theorem sq_pos : 0 < 1-c^2 := by
  obtain ⟨l,r⟩ := abs_lt.mp hc
  linarith only [mul_pos (sub_pos.mpr r) (sub_pos.mpr l)]

theorem rho_sq : rho c ^ 2 = 1-c^2 := Real.sq_sqrt (sq_pos hc).le
theorem rho_pos : 0 < rho c := Real.sqrt_pos.mpr (sq_pos hc)

theorem den_pos : 0 < den a c y := by
  have b : |sign a*c*sin y| < 1 := by
    rw [abs_mul,abs_mul,show |sign a| = 1 by cases a <;> simp [sign],one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans_lt hc
  unfold den
  linarith only [(abs_lt.mp b).1]

theorem track_unit : (track a tilt d c y).h^2 + (track a tilt d c y).w^2 = 1 := by
  change H a c y ^ 2 + W a c y ^ 2 = 1
  rw [H,W,div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero _ (den_pos a hc y).ne'),
    mul_pow,rho_sq hc,cos_sq',one_mul,den]
  linear_combination (sin y ^ 2 - c^2*sin y^2) * sign_sq a

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
