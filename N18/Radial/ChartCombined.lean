import N18.Radial.ChartSeriesTriple

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Box
open Finset


open Mesh Real


namespace Zone
variable (D : Zone) (a : Bool)


open Fixed.Series


def entries (d : ℝ) (p q : Three) (z : Point) : Triple (Partials ℝ) :=
  Triple.parts d (D.c.val z) (D.offset a z) ((D.X a).val z) p q

def group (B : Triple (Partials ℝ)) (z : Point) :=
  B.join (D.α.sin.val z) ((D.U a).val z)

def grad (B : Triple (Partials ℝ)) (z : Point) (i : Pair) :=
  D.motion a (D.group a B z) z i + B.lat.v*D.α.sin.grad z i +
    B.axis.v*(D.U a).grad z i

def slope (B : Triple (Partials ℝ)) (z : Point) (i : Pair) :=
  D.slopePart a (D.group a B z) z i + B.lat.x*D.α.sin.grad z i +
    B.axis.x*(D.U a).grad z i

def extra (P : Partials ℝ) (F : Jet) (z : Point) (i j : Pair) :=
  P.v*F.hess z i j + D.biasPart a P z i*F.grad z j + D.biasPart a P z j*F.grad z i

def hess (B : Triple (Partials ℝ)) (z : Point) (i j : Pair) :=
  let F := D.group a B z
  F.xx*(D.X a).grad z i*(D.X a).grad z j + F.x*(D.X a).hess z i j +
    D.slope a B z i*(D.X a).grad z j + D.slope a B z j*(D.X a).grad z i +
    D.extra a B.lat D.α.sin z i j + D.extra a B.axis (D.U a) z i j +
    F.w*(D.cross a).hess z i j

variable (d : ℝ) (p q : Three) (z : Point)

theorem combined_val :
    (D.combined a d p q).val z = (D.group a (D.entries a d p q z) z).v := by
  simp only [combined,Jet.add,Jet.mul,mix_val]
  rfl

theorem combined_grad (i : Pair) :
    (D.combined a d p q).grad z i = D.grad a (D.entries a d p q z) z i := by
  simp only [combined,Jet.add,Jet.mul,mix_val,mix_grad,grad,group,Triple.join,Triple.joined,
    motion,biasPart,entries,Triple.parts,coeff]
  ring

set_option maxHeartbeats 900000 in
theorem combined_hess (i j : Pair) :
    (D.combined a d p q).hess z i j = D.hess a (D.entries a d p q z) z i j := by
  simp only [combined,Jet.add,Jet.mul,mix_val,mix_grad,mix_hess,hess,group,Triple.join,
    Triple.joined,curvature,extra,slope,motion,slopePart,biasPart,entries,Triple.parts,coeff]
  ring

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
