import N18.Radial.ChartCurvatureSetup

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power
open Real

variable (a : Bool) (d : ℝ) {c : ℝ} (hc : |c| < 1) (y : ℝ)

theorem mass_c (b : Bool) : Two.At (fun x => weight a false d x y b) c := by
  cases b
  · refine ⟨?_,hasDerivAt_const _ _⟩
    simpa [weight] using ((hasDerivAt_id' c).div_const d).const_sub 1
  · refine ⟨?_,hasDerivAt_const _ _⟩
    simpa [weight] using! ((hasDerivAt_id' c).div_const d).add
      (((hasDerivAt_id' c).const_mul (sign a)).mul_const (sin y))

theorem mass_y (b : Bool) : Two.At (fun z => weight a true d c z b) y := by
  cases b
  · exact ⟨hasDerivAt_const _ _,hasDerivAt_const _ _⟩
  · refine ⟨((hasDerivAt_sin y).const_mul (sign a*c)).const_add _,?_⟩
    simpa [weight] using (hasDerivAt_cos y).const_mul (sign a*c)

theorem den_c : HasDerivAt (fun x => den a x y) (sign a*sin y) c := by
  simpa [den] using
    ((((hasDerivAt_id' c).const_mul (sign a)).mul_const (sin y)).const_add 1)

theorem den_y : HasDerivAt (den a c) (sign a*c*cos y) y :=
  ((hasDerivAt_sin y).const_mul (sign a*c)).const_add _

include hc in
theorem rho_c : HasDerivAt rho (-c/rho c) c := by
  have e := (Real.hasDerivAt_sqrt (sq_pos hc).ne').comp c
    (((hasDerivAt_id' c).pow 2).const_sub 1)
  convert e using 1 <;> first | rfl | (norm_num [rho]; ring)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
