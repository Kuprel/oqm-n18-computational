import N18.Radial.ChartCurvatureWeights

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power
open Real

variable (a : Bool) (d : ℝ) {c : ℝ} (hc : |c| < 1) (y : ℝ)

include hc
theorem H_c : HasDerivAt (fun x => H a x y) (speed a false c y * W a c y) c := by
  have z := (den_pos a hc y).ne'
  have r := (rho_pos hc).ne'
  have e := ((hasDerivAt_id' c).add_const (sign a*sin y)).div (den_c a y) z
  convert e using 1 <;> try rfl
  simp only [speed,Bool.false_eq_true,if_false,W]
  field_simp
  rw [cos_sq',den]
  linear_combination sin y ^ 2 * sign_sq a

theorem W_c : HasDerivAt (fun x => W a x y) (-(speed a false c y * H a c y)) c := by
  have z := (den_pos a hc y).ne'
  have r := (rho_pos hc).ne'
  have e := ((rho_c hc).mul_const (cos y)).div (den_c a y) z
  convert e using 1 <;> try rfl
  simp only [speed,Bool.false_eq_true,if_false,H]
  field_simp
  rw [rho_sq hc,den]
  ring

theorem V_c : HasDerivAt (fun x => speed a false x y) (accel a false c y) c := by
  have z := (den_pos a hc y).ne'
  have r := (rho_pos hc).ne'
  have e := (hasDerivAt_const c (cos y)).div ((rho_c hc).mul (den_c a y)) (mul_ne_zero r z)
  convert e using 1 <;> try rfl
  simp only [Pi.mul_apply,accel,speed,Bool.false_eq_true,if_false]
  field_simp
  ring

theorem track_c : State.At (fun x => track a false d x y) c :=
  ⟨H_c a hc y,W_c a hc y,hasDerivAt_const _ _,V_c a hc y,mass_c a d y⟩

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
