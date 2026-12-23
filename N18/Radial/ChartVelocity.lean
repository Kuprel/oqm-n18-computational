import N18.Radial.ChartSpeed

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


def speed (y : Point) (i : Pair) :=
  (sign a*D.R.val y*D.c.grad y i/D.root.val y + D.root.val y*D.θ.grad y i) /
    (D.denom a).val y

variable (h : D.Good) {y : Point} (hy : y ∈ cube Pair)
include h hy

theorem U_grad (i : Pair) : (D.U a).grad y i = (D.H a).val y*D.speed a y i := by
  have hd := (D.denom_pos a h hy).ne'
  have hr := (D.root_pos h hy).ne'
  have r : D.R.val y^2 = 1-D.t.val y^2 := by linarith only [D.t_circle y]
  rw [U,Jet.div_grad _ _ _ hd]
  change (D.c.grad y i + sign a*D.t.grad y i -
    (D.U a).val y*(D.denom a).grad y i) / (D.denom a).val y = _
  rw [U_fraction,H_fraction,speed,denom_grad,offset,drift,t_grad]
  field_simp
  rw [denom_eq]
  cases a <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> ring_nf <;>
    simp only [D.root_square h hy,r] <;> ring

theorem H_grad (i : Pair) : (D.H a).grad y i = -(D.U a).val y*D.speed a y i := by
  have hd := (D.denom_pos a h hy).ne'
  have hr := (D.root_pos h hy).ne'
  have r : D.R.val y^2 = 1-D.t.val y^2 := by linarith only [D.t_circle y]
  rw [H,Jet.div_grad _ _ _ hd]
  change (D.R.val y*(sign a*D.root.grad y i) + sign a*D.root.val y*D.R.grad y i -
    (D.H a).val y*(D.denom a).grad y i) / (D.denom a).val y = _
  rw [U_fraction,H_fraction,speed,denom_grad,offset,drift,t_grad,R_grad,D.root_grad h hy]
  field_simp
  rw [denom_eq]
  cases a <;> simp only [sign,Bool.false_eq_true,if_false,if_true] <;> ring_nf <;>
    simp only [D.root_square h hy,r] <;> ring

theorem X_grad (i : Pair) : (D.X a).grad y i =
    D.climb a y * D.α.grad y i + D.turn a y * D.φ.grad y i + D.spin a y * D.speed a y i := by
  simp only [X,Jet.add,Jet.mul,Jet.sin,Jet.cos,Jet.comp,D.U_grad a h hy,D.H_grad a h hy,
    climb,turn,spin]
  ring

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
