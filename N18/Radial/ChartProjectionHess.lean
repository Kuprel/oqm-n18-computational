import N18.Radial.ChartAcceleration

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


def spatial (y : Point) (i j : Pair) :=
    -(D.X a).val y * (D.α.grad y i*D.α.grad y j) +
      (D.H a).val y*D.α.sin.val y*D.φ.sin.val y *
        (D.α.grad y i*D.φ.grad y j + D.α.grad y j*D.φ.grad y i) -
      (D.H a).val y*D.α.cos.val y*D.φ.cos.val y * (D.φ.grad y i*D.φ.grad y j)

def middle (y : Point) (i : Pair) :=
    ((D.H a).val y*D.α.cos.val y+(D.U a).val y*D.α.sin.val y*D.φ.cos.val y)*D.α.grad y i +
      (D.U a).val y*D.α.cos.val y*D.φ.sin.val y*D.φ.grad y i

def axialTerm (y : Point) (i j : Pair) :=
    (D.U a).hess y i j*D.α.sin.val y + (D.H a).hess y i j*D.α.cos.val y*D.φ.cos.val y

theorem α_flat (z : Point) (i j : Pair) : D.α.hess z i j = 0 :=
  Jet.affine_hess _ _ _ _ _ _

theorem φ_flat (z : Point) (i j : Pair) : D.φ.hess z i j = 0 :=
  Jet.affine_hess _ _ _ _ _ _

set_option maxHeartbeats 750000 in
theorem X_hess (h : D.Good) {y : Point} (hy : y ∈ cube Pair) (i j : Pair) :
    (D.X a).hess y i j = D.spatial a y i j + D.middle a y i*D.speed a y j +
      D.middle a y j*D.speed a y i + D.axialTerm a y i j := by
  simp only [spatial,middle,axialTerm,X,Jet.add,Jet.mul,Jet.sin,Jet.cos,Jet.comp,
    D.U_grad a h hy,D.H_grad a h hy,α_flat,φ_flat,mul_zero,add_zero]
  ring

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
