import N18.Radial.ChartSpin

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


namespace Jet
variable (F G : Jet) (y : Point) (h : G.val y ≠ 0)
include h

theorem div_grad (i : Pair) :
    (F.div G).grad y i = (F.grad y i - (F.div G).val y*G.grad y i)/G.val y := by
  simp only [div,mul,inv,comp]
  field_simp
  ring

theorem div_hess (i j : Pair) :
    (F.div G).hess y i j = (F.hess y i j - (F.div G).val y*G.hess y i j -
      (F.div G).grad y i*G.grad y j - (F.div G).grad y j*G.grad y i)/G.val y := by
  simp only [div,mul,inv,comp]
  field_simp
  ring

end Jet

namespace Zone
variable (D : Zone)

theorem t_grad (z : Point) (i : Pair) : D.t.grad z i = D.R.val z*D.θ.grad z i := rfl

theorem R_grad (z : Point) (i : Pair) : D.R.grad z i = -D.t.val z*D.θ.grad z i := rfl

theorem t_hess (z : Point) (i j : Pair) :
    D.t.hess z i j = -D.t.val z*(D.θ.grad z i*D.θ.grad z j) := by
  change _ + D.R.val z*D.θ.hess z i j = _
  rw [show D.θ.hess z i j = 0 from Jet.affine_hess _ _ _ _ _ _,mul_zero,add_zero]
  rfl

theorem R_hess (z : Point) (i j : Pair) :
    D.R.hess z i j = -D.R.val z*(D.θ.grad z i*D.θ.grad z j) := by
  change _ + -D.t.val z*D.θ.hess z i j = _
  rw [show D.θ.hess z i j = 0 from Jet.affine_hess _ _ _ _ _ _,mul_zero,add_zero]
  rfl

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
