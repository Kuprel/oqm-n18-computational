import N18.Radial.ChartNodeBill

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


structure Sizes where
  c : Interval
  θ : Interval
  α : Interval
  φ : Interval

structure Sizes.Holds (W : Sizes) (D : Zone) : Prop where
  c : W.c.Holds (Mesh.rad D.u.bias.2 - Mesh.rad D.u.bias.1)
  θ : W.θ.Holds (Chart.Series.angle D.u.tilt.2 - Chart.Series.angle D.u.tilt.1)
  α : W.α.Holds (D.tile.b-D.tile.a)
  φ : W.φ.Holds (D.tile.e-D.tile.d)
  hc : Mesh.rad D.u.bias.1 ≤ Mesh.rad D.u.bias.2
  ht : Chart.Series.angle D.u.tilt.1 ≤ Chart.Series.angle D.u.tilt.2

namespace Sizes
variable (W : Sizes)

def dc (i : Pair) := gate i (false,false) W.c
def dt (i : Pair) := gate i (false,true) W.θ
def da (i : Pair) := gate i (true,false) W.α
def dp (i : Pair) := gate i (true,true) W.φ

variable {W} {D : Zone} (b : W.Holds D) (v : Point) (i : Pair)
include b

theorem Holds.dc : (W.dc i).Holds (D.c.grad v i) := by
  rw [Zone.c,Jet.affine_grad]
  exact b.c.gate i _

theorem Holds.dt : (W.dt i).Holds (D.θ.grad v i) := by
  rw [Zone.θ,Jet.affine_grad]
  exact b.θ.gate i _

theorem Holds.da : (W.da i).Holds (D.α.grad v i) := by
  rw [Zone.α,Jet.affine_grad]
  exact b.α.gate i _

theorem Holds.dp : (W.dp i).Holds (D.φ.grad v i) := by
  rw [Zone.φ,Jet.affine_grad]
  exact b.φ.gate i _

end Sizes

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
