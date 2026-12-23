import N18.Radial.ChartUnit

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


def spin (y : Point) :=
  (D.H a).val y*D.α.sin.val y-(D.U a).val y*D.α.cos.val y*D.φ.cos.val y

def climb (y : Point) :=
  (D.U a).val y*D.α.cos.val y-(D.H a).val y*D.α.sin.val y*D.φ.cos.val y

def turn (y : Point) := -(D.H a).val y*D.α.cos.val y*D.φ.sin.val y

theorem X_formula (y : Point) : (D.X a).val y =
    (D.U a).val y*D.α.sin.val y+(D.H a).val y*D.α.cos.val y*D.φ.cos.val y := rfl

variable (h : D.Good) {y : Point} (hy : y ∈ cube Pair)

include h hy

theorem spin_eq : (D.X a).val y^2 + D.spin a y^2 + (D.α.cos.val y*D.φ.sin.val y)^2 = 1 := by
  rw [X_formula,spin]
  linear_combination (D.α.sin.val y^2+(D.α.cos.val y*D.φ.cos.val y)^2)*D.unit a h hy +
    circle D.α y + (D.α.cos.val y)^2 * circle D.φ y

theorem climb_eq : (D.X a).val y^2 + D.climb a y^2 + ((D.H a).val y*D.φ.sin.val y)^2 = 1 := by
  rw [X_formula,climb]
  linear_combination ((D.U a).val y^2+((D.H a).val y*D.φ.cos.val y)^2)*circle D.α y +
    D.unit a h hy + (D.H a).val y^2 * circle D.φ y

theorem X_mem : (D.X a).val y ∈ Icc (-1:ℝ) 1 := by
  have u : (D.X a).val y^2 ≤ 1 := by
    linarith only [D.spin_eq a h hy,sq_nonneg (D.spin a y),sq_nonneg (D.α.cos.val y*D.φ.sin.val y)]
  exact abs_le.mp (by nlinarith only [sq_abs ((D.X a).val y),u])

theorem spin_bound : |D.spin a y| ≤ √(1-(D.X a).val y^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith only [D.spin_eq a h hy,sq_nonneg (D.α.cos.val y*D.φ.sin.val y)]

theorem climb_bound : |D.climb a y| ≤ √(1-(D.X a).val y^2) := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  linarith only [D.climb_eq a h hy,sq_nonneg ((D.H a).val y*D.φ.sin.val y)]

theorem turn_bound : |D.turn a y| ≤ √(1-(D.X a).val y^2) := by
  have w : D.turn a y^2 =
      ((D.H a).val y*D.φ.sin.val y)^2*D.α.cos.val y^2 := by rw [turn]; ring
  have c : D.α.cos.val y^2 ≤ 1 := by linarith only [circle D.α y,sq_nonneg (D.α.sin.val y)]
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs,w]
  apply (mul_le_of_le_one_right (sq_nonneg _) c).trans
  linarith only [D.climb_eq a h hy,sq_nonneg (D.climb a y)]

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
