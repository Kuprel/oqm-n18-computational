import N18.Radial.ChartSeriesRead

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


def offset (z : Point) := sign a*D.t.val z
def drift (z : Point) (i : Pair) := sign a*D.c.val z*D.t.grad z i
def coeff (d : ℝ) (p q : Power.P) (z : Point) :=
  partials d (D.c.val z) (D.offset a z) ((D.X a).val z) p q

theorem cross_val (z : Point) : (D.cross a).val z = D.c.val z*D.offset a z := by
  simp only [cross,Jet.mul,Jet.scale,offset]
  ring

theorem cross_grad (z : Point) (i : Pair) :
    (D.cross a).grad z i = D.c.grad z i*D.offset a z+D.drift a z i := by
  simp only [cross,Jet.mul,Jet.scale,offset,drift]
  ring

theorem c_flat (z : Point) (i j : Pair) : D.c.hess z i j = 0 :=
  Jet.affine_hess _ _ _ _ _ _

variable (d : ℝ) (p q : Power.P) (z : Point)

theorem mix_val : (D.mix a d p q).val z = (D.coeff a d p q z).v := by
  rw [mix_eq]
  simp only [coeff,partials,value,affine,offset]
  ring

def biasPart (P : Partials ℝ) (z : Point) (i : Pair) :=
  P.c*D.c.grad z i + P.w*D.drift a z i

def slopePart (P : Partials ℝ) (z : Point) (i : Pair) :=
  P.cx*D.c.grad z i + P.wx*D.drift a z i

def motion (P : Partials ℝ) (z : Point) (i : Pair) :=
  P.x*(D.X a).grad z i + D.biasPart a P z i

def curvature (P : Partials ℝ) (z : Point) (i j : Pair) :=
  P.xx * (D.X a).grad z i * (D.X a).grad z j + P.x * (D.X a).hess z i j +
  D.slopePart a P z i * (D.X a).grad z j + D.slopePart a P z j * (D.X a).grad z i +
  P.w*(D.cross a).hess z i j

theorem mix_grad (i : Pair) :
    (D.mix a d p q).grad z i = D.motion a (D.coeff a d p q z) z i := by
  simp only [mix,Jet.add,Jet.mul,Jet.sub,Jet.scale,Jet.const,fraction,Poly.atJet,Jet.comp,
    motion,biasPart,cross_val,cross_grad,coeff,partials,changeRate,value,affine]
  ring

set_option maxHeartbeats 900000 in
theorem mix_hess (i j : Pair) :
    (D.mix a d p q).hess z i j = D.curvature a (D.coeff a d p q z) z i j := by
  simp only [mix,Jet.add,Jet.mul,Jet.sub,Jet.scale,Jet.const,fraction,Poly.atJet,Jet.comp,
    curvature,slopePart,cross_val,cross_grad,coeff,partials,changeRate,value,affine,c_flat]
  ring

end Zone
end Chart.Box
end
end N18.Interpolation.LabelLaw.Ball
