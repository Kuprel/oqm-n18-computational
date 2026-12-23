import N18.Radial.ChartBalancePair

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


variable (D : Zone) (a : Bool) (e : D.Good) {y : Box.Point} (hy : y ∈ cube Pair)

theorem gram_eq (x z r : ℝ) :
    gram x z r = (x-r*z)^2 - (1-r^2)*(1-z^2) := by
  rw [gram]
  ring

include e hy

theorem sphere_gram : gram ((D.X a).val y) (D.α.sin.val y) ((D.U a).val y) ≤ 0 := by
  have p : 1-(D.U a).val y^2 = (D.H a).val y^2 := by linarith only [D.unit a e hy]
  have q : 1-D.α.sin.val y^2 = D.α.cos.val y^2 := by linarith only [Zone.circle D.α y]
  rw [gram_eq,p,q,Zone.X_formula,add_sub_cancel_left,mul_pow,mul_pow]
  apply sub_nonpos.mpr
  exact mul_le_of_le_one_right (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (by linarith only [Zone.circle D.φ y,sq_nonneg (D.φ.sin.val y)])

theorem project :
    Project (D.c.val y) (D.α.sin.val y) (D.offset a y) ((D.X a).val y) ((D.U a).val y) := by
  have h : |D.offset a y| ≤ 1 := by
    rw [Zone.offset,abs_mul,show |sign a|=1 by cases a <;> simp [sign],one_mul]
    exact Real.abs_sin_le_one _
  have g : |(D.U a).val y| ≤ 1 := by
    nlinarith only [D.unit a e hy,sq_nonneg ((D.H a).val y),sq_abs ((D.U a).val y)]
  exact ⟨h,abs_le.mpr (D.X_mem a e hy),g,conditional_rate D a e hy,sphere_gram D a e hy⟩

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
