import N18.Radial.ChartPatchCost

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


variable (h : D.Good) {y : Point} (hy : y ∈ cube Pair)

theorem circle (w : Jet) (z : Point) : w.sin.val z ^ 2 + w.cos.val z ^ 2 = 1 :=
  Real.sin_sq_add_cos_sq _

theorem t_circle (z : Point) : D.t.val z ^ 2 + D.R.val z ^ 2 = 1 :=
  circle D.θ z

theorem denom_eq (z : Point) : (D.denom a).val z = 1+sign a*D.c.val z*D.t.val z := rfl

theorem U_fraction (z : Point) :
    (D.U a).val z = (D.c.val z+sign a*D.t.val z)/(D.denom a).val z :=
  Jet.div_val _ _ _

theorem H_fraction (z : Point) :
    (D.H a).val z = sign a*D.root.val z*D.R.val z/(D.denom a).val z :=
  Jet.div_val _ _ _

include h hy

theorem root_pos : 0 < D.root.val y := by
  rw [root_eq]
  apply Real.sqrt_pos.mpr
  obtain ⟨l,r⟩ := abs_lt.mp (h y hy)
  linarith only [mul_pos (sub_pos.mpr r) (sub_pos.mpr l)]

theorem root_square : D.root.val y^2 = 1 - D.c.val y^2 := by
  have a := D.root_pos h hy
  rw [root_eq] at a ⊢
  exact Real.sq_sqrt (Real.sqrt_pos.mp a).le

theorem unit : (D.U a).val y^2 + (D.H a).val y^2 = 1 := by
  have t : D.R.val y^2 = 1-D.t.val y^2 := by linarith only [D.t_circle y]
  rw [U_fraction,H_fraction,div_pow,div_pow,← add_div,div_eq_iff (pow_ne_zero 2
    (D.denom_pos a h hy).ne'),mul_pow,mul_pow,sign_sq,D.root_square h hy,t,denom_eq]
  cases a <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> ring

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
