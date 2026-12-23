import N18.Radial.ChartQuotient

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


theorem denom_grad (z : Point) (i : Pair) :
    (D.denom a).grad z i = D.c.grad z i*D.offset a z+D.drift a z i := by
  change (0:ℝ)+(D.cross a).grad z i = _
  rw [zero_add,D.cross_grad]

theorem denom_hess (z : Point) (i j : Pair) :
    (D.denom a).hess z i j = (D.cross a).hess z i j := by
  change (0:ℝ)+(D.cross a).hess z i j = _
  rw [zero_add]

theorem cross_hess (z : Point) (i j : Pair) :
    (D.cross a).hess z i j = sign a * (D.R.val z *
      (D.c.grad z i*D.θ.grad z j+D.c.grad z j*D.θ.grad z i) -
      D.c.val z*D.t.val z*(D.θ.grad z i*D.θ.grad z j)) := by
  simp only [cross,Jet.mul,Jet.scale,c_flat,t_grad,t_hess]
  ring

variable (h : D.Good) {y : Point} (hy : y ∈ cube Pair)
include h hy

theorem root_grad (i : Pair) : D.root.grad y i = -(D.c.val y*D.c.grad y i)/D.root.val y := by
  have hr := (D.root_pos h hy).ne'
  have eq : Real.sqrt (((Jet.const 1).sub (D.c.mul D.c)).val y) = D.root.val y := rfl
  change 1/(2*Real.sqrt _)*_ = _
  rw [eq]
  simp only [Jet.sub,Jet.add,Jet.mul,Jet.scale,Jet.const]
  field_simp
  ring

theorem root_hess (i j : Pair) : D.root.hess y i j =
    -(D.c.grad y i*D.c.grad y j)/D.root.val y^3 := by
  have hr := (D.root_pos h hy).ne'
  have eq : Real.sqrt (((Jet.const 1).sub (D.c.mul D.c)).val y) = D.root.val y := rfl
  change -1/(4*Real.sqrt _^3)*_ + 1/(2*Real.sqrt _)*_ = _
  rw [eq]
  simp only [Jet.sub,Jet.add,Jet.mul,Jet.scale,Jet.const,c_flat]
  field_simp
  rw [D.root_square h hy]
  ring

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
