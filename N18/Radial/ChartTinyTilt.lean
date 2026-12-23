import N18.Radial.ChartTinyStrip
import N18.Radial.ChartDensity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny
open Curvature Real Mesh


/-- The normalized axis is shared between the two conditional directions.
Its length before normalization is `k`. -/
structure Tilt where
  c : ℝ
  t : ℝ
  bias : c ∈ Icc (0:ℝ) (7/100)
  tilt : t ∈ Icc (0:ℝ) 1

namespace Tilt
variable (T : Tilt)

def s := √(1-T.t^2)
def u := √(1-T.c^2) * T.s
def k := √(1-(T.c*T.s)^2)

theorem s_sq : T.s^2 = 1-T.t^2 :=
  Real.sq_sqrt (by nlinarith [T.tilt.1,T.tilt.2])

theorem k_sq : T.k^2 = 1-(T.c*T.s)^2 := by
  apply Real.sq_sqrt
  rw [mul_pow,T.s_sq]
  nlinarith [T.bias.1,T.bias.2,sq_nonneg (T.c*T.t)]

theorem k_norm : T.t^2+T.u^2 = T.k^2 := by
  rw [u,mul_pow,Real.sq_sqrt (by nlinarith [T.bias.1,T.bias.2]),
    T.k_sq,mul_pow,T.s_sq]
  ring

theorem k_pos : 0 < T.k := by
  have h : 0 < T.k^2 := by
    rw [T.k_sq,mul_pow,T.s_sq]
    nlinarith [T.bias.1,T.bias.2,sq_nonneg (T.c*T.t)]
  exact lt_of_le_of_ne (sqrt_nonneg _) (fun g => by rw [← g] at h; norm_num at h)

theorem k_le : T.k ≤ 1 := by
  nlinarith [T.k_sq,sq_nonneg (T.c*T.s)]

def rot : Rotation where
  h := T.t/T.k
  w := T.u/T.k
  ε := 1
  norm := by
    rw [div_pow,div_pow,← add_div,T.k_norm,div_self ((pow_pos T.k_pos 2).ne')]
  unit := one_pow _

def xi (R : Frame) := T.k*(rect T.rot R).1
def e (R : Frame) := foldSign T.rot R
def eps (R : Frame) (a : Bool) := sign a*T.e R
def den (a : Bool) := 1 + sign a*T.c*T.t
def star (R : Frame) (a : Bool) :=
  (T.xi R + T.eps R a * T.c * Hats.height R)/T.den a

theorem xi_range (R : Frame) : T.xi R ∈ Icc 0 T.k :=
  ⟨mul_nonneg T.k_pos.le (rect_range T.rot R).1.1,
    mul_le_of_le_one_right T.k_pos.le (rect_range T.rot R).1.2⟩

theorem e_sq (R : Frame) : T.e R ^ 2 = 1 := fold_sq _ _
theorem eps_sq (R : Frame) (a : Bool) : T.eps R a ^ 2 = 1 := by
  rw [eps,mul_pow,sign_sq,e_sq,one_mul]

theorem eps_den (R : Frame) (a : Bool) :
    T.eps R a * T.e R = sign a := by
  rw [eps,mul_assoc,← sq,T.e_sq,mul_one]

theorem den_ge (a : Bool) : 1-T.c ≤ T.den a := by
  have h₁ := mul_nonneg T.bias.1 T.tilt.1
  have h₂ := mul_le_of_le_one_right T.bias.1 T.tilt.2
  cases a <;> simp only [den,sign,Bool.false_eq_true,if_true,if_false] <;>
    linarith only [h₁,h₂,T.bias.1]

theorem den_pos (a : Bool) : 0 < T.den a := by linarith only [T.den_ge a,T.bias.2]

theorem axis_eq (R : Frame) :
    T.t*Hats.height R + T.u*(capAxis R).x = T.e R * T.xi R := by
  rw [rect_height T.rot R,rect_cap T.rot R]
  unfold xi e zCoord xCoord
  generalize (rect T.rot R).1 = x
  generalize (rect T.rot R).2 = y
  generalize foldSign T.rot R = e'
  change T.t*(e'*(T.t/T.k*x + T.u/T.k*side x y)) +
    T.u*(e'*(1*(T.u/T.k*x - T.t/T.k*side x y))) = e'*(T.k*x)
  have h := T.k_pos.ne'
  field_simp
  linear_combination e'*x*T.k_norm

theorem coord_eq {R : Frame} (hR : Interior R) (a : Bool) :
    Chart.coord T.c T.t a (latitude R) (longitude R) = T.eps R a * T.star R a := by
  rw [Chart.coord,latitude_eq,mul_assoc _ (cos (latitude R)),← Chart.cap_x hR]
  have h : T.eps R a * T.xi R =
      sign a * (T.t*Hats.height R + T.u*(capAxis R).x) := by
    rw [T.axis_eq,eps,mul_assoc]
  change (T.c+sign a*T.t)/T.den a*Hats.height R +
    (sign a*√(1-T.c^2)*T.s)/T.den a*(capAxis R).x = _
  rw [mul_assoc (sign a),← show T.u = √(1-T.c^2)*T.s from rfl,star]
  have hd := (T.den_pos a).ne'
  field_simp
  linear_combination -h - T.c*Hats.height R*T.eps_sq R a

end Tilt

end Chart.Tiny
end
end N18.Interpolation.LabelLaw.Ball
