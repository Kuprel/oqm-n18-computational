import N18.Radial.ChartCostPanel

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


def gram (x z r : ℝ) := r^2 + z^2 - 2*x*z*r + x^2 - 1

structure Project (c z t x r : ℝ) : Prop where
  tilt : |t| ≤ 1
  coord : |x| ≤ 1
  axis : |r| ≤ 1
  rate : r*(1+c*t) = c+t
  bound : gram x z r ≤ 0

def weight (c t : ℝ) := 1+c*t

variable (D : Zone) (a : Bool) (e : D.Good) {y : Box.Point} (hy : y ∈ cube Pair)
include e hy

theorem conditional_rate :
    (D.U a).val y * weight (D.c.val y) (D.offset a y) = D.c.val y+D.offset a y := by
  have l : weight (D.c.val y) (D.offset a y) = (D.denom a).val y := by
    rw [Zone.denom_eq,weight,Zone.offset]
    ring
  rw [l,D.U_fraction,div_mul_cancel₀ _ (D.denom_pos a e hy).ne']
  rfl

theorem conditional_coord :
    (D.X a).val y * weight (D.c.val y) (D.offset a y) =
      (D.c.val y+D.offset a y)*D.α.sin.val y +
      sign a*D.root.val y*D.R.val y*D.α.cos.val y*D.φ.cos.val y := by
  have l : weight (D.c.val y) (D.offset a y) = (D.denom a).val y := by
    rw [Zone.denom_eq,weight,Zone.offset]
    ring
  have f := conditional_rate D a e hy
  rw [l] at f ⊢
  have g : (D.H a).val y * (D.denom a).val y = sign a*D.root.val y*D.R.val y := by
    rw [D.H_fraction,div_mul_cancel₀ _ (D.denom_pos a e hy).ne']
  rw [Zone.X_formula,← f,← g]
  ring

theorem at_pair :
    (D.X true).val y * (1+D.c.val y*D.t.val y) +
      (D.X false).val y * (1-D.c.val y*D.t.val y) =
      2 * D.c.val y * D.α.sin.val y := by
  have p := conditional_coord D true e hy
  have q := conditional_coord D false e hy
  simp only [weight,Zone.offset,sign,if_true,Bool.false_eq_true,if_false] at p q
  linear_combination p + q

end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
