import N18.Radial.ChartVelocity

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


def curve (A : Jet) (z : Point) (i j : Pair) (n : ℝ) :=
  (n - A.val z*(D.cross a).hess z i j -
    A.grad z i*(D.denom a).grad z j - A.grad z j*(D.denom a).grad z i) /
      (D.denom a).val z

def bend (z : Point) (i j : Pair) :=
  sign a * (D.root.hess z i j*D.R.val z + D.root.grad z i*D.R.grad z j +
    D.root.grad z j*D.R.grad z i + D.root.val z*D.R.hess z i j)

variable (h : D.Good) {y : Point} (hy : y ∈ cube Pair)
include h hy

theorem U_hess (i j : Pair) :
    (D.U a).hess y i j = D.curve a (D.U a) y i j (sign a*D.t.hess y i j) := by
  rw [U,Jet.div_hess _ _ _ (D.denom_pos a h hy).ne',curve,denom_hess]
  simp only [Jet.add,Jet.scale,c_flat,zero_add]

theorem H_hess (i j : Pair) :
    (D.H a).hess y i j = D.curve a (D.H a) y i j (D.bend a y i j) := by
  have e : ((D.root.scale (sign a)).mul D.R).hess y i j = D.bend a y i j := by
    simp only [Jet.mul,Jet.scale,bend]
    ring
  rw [H,Jet.div_hess _ _ _ (D.denom_pos a h hy).ne',curve,denom_hess,e]

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
