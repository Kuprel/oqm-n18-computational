import N18.Radial.ChartCurvatureBias

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power
open Real

variable (a : Bool) (d : ℝ) {c : ℝ} (hc : |c| < 1) (y : ℝ)

include hc
theorem H_y : HasDerivAt (H a c) (speed a true c y * W a c y) y := by
  have z := (den_pos a hc y).ne'
  have e := (((hasDerivAt_sin y).const_mul (sign a)).const_add c).div (den_y a y) z
  convert e using 1 <;> try rfl
  simp only [speed,if_true,W]
  field_simp
  rw [rho_sq hc,den]
  ring

theorem W_y : HasDerivAt (W a c) (-(speed a true c y * H a c y)) y := by
  have z := (den_pos a hc y).ne'
  have e := ((hasDerivAt_cos y).const_mul (rho c)).div (den_y a y) z
  convert e using 1 <;> try rfl
  simp only [speed,if_true,H]
  field_simp
  rw [cos_sq',den]
  cases a <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> ring

theorem V_y : HasDerivAt (speed a true c) (accel a true c y) y := by
  have z := (den_pos a hc y).ne'
  have e := (hasDerivAt_const y (sign a*rho c)).div (den_y a y) z
  convert e using 1 <;> try rfl
  simp only [accel,if_true]
  field_simp
  cases a <;> simp [sign]

theorem track_y : State.At (track a true d c) y :=
  ⟨H_y a hc y,W_y a hc y,hasDerivAt_const _ _,V_y a hc y,mass_y a d y⟩

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
