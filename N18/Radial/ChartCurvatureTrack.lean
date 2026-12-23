import N18.Radial.ChartCurvatureSmooth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

variable {Z : Type} [TopologicalSpace Z] {z : Z}

open Real
variable (a tilt : Bool) (d : ℝ) {c y : Z → ℝ}
  (f : ContinuousAt c z) (g : ContinuousAt y z) (hc : |c z| < 1)

include f g
theorem weight_regular (b : Bool) :
    Two.Regular (fun t => weight a tilt d (c t) (y t) b) z := by
  have V : ContinuousAt (fun t => c t/d) z := f.div_const _
  cases b <;> cases tilt <;> constructor <;> simp only [weight,Bool.false_eq_true,if_true,if_false]
    <;> fun_prop

include hc
theorem track_regular : State.Regular (fun t => track a tilt d (c t) (y t)) z := by
  have hs : ContinuousAt (fun t => sin (y t)) z := continuous_sin.continuousAt.comp g
  have ht : ContinuousAt (fun t => cos (y t)) z := continuous_cos.continuousAt.comp g
  have V : ContinuousAt (fun t => den a (c t) (y t)) z :=
    continuousAt_const.add ((continuousAt_const.mul f).mul hs)
  have F : ContinuousAt (fun t => rho (c t)) z :=
    (continuousAt_const.sub (f.pow 2)).sqrt
  have nz := (den_pos a hc (y z)).ne'
  have nr := (rho_pos hc).ne'
  refine ⟨(f.add (continuousAt_const.mul hs)).div V nz,
    (F.mul ht).div V nz,continuousAt_const,?_,?_,weight_regular a tilt d f g⟩
  · cases tilt
    · exact ht.div (F.mul V) (mul_ne_zero nr nz)
    · exact (continuousAt_const.mul F).div V nz
  · cases tilt
    · exact (ht.div (F.mul V) (mul_ne_zero nr nz)).mul
        ((f.div (F.pow 2) (pow_ne_zero _ nr)).sub ((continuousAt_const.mul hs).div V nz))
    · exact (((F.mul f).mul ht).neg).div (V.pow 2) (pow_ne_zero _ nz)

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
