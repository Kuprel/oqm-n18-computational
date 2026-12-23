import N18.Radial.ChartCombined

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


abbrev Vector := Pair → Interval
abbrev Matrix := Pair → Pair → Interval

structure Geometry where
  c : Interval
  w : Interval
  x : Interval
  z : Interval
  u : Interval
  dc : Vector
  dw : Vector
  dx : Vector
  dz : Vector
  du : Vector
  ddw : Matrix
  ddx : Matrix
  ddz : Matrix
  ddu : Matrix

structure Geometry.Holds (G : Geometry) (D : Zone) (a : Bool) (y : Point) : Prop where
  c : G.c.Holds (D.c.val y)
  w : G.w.Holds (D.offset a y)
  x : G.x.Holds ((D.X a).val y)
  z : G.z.Holds (D.α.sin.val y)
  u : G.u.Holds ((D.U a).val y)
  dc : ∀ i, (G.dc i).Holds (D.c.grad y i)
  dw : ∀ i, (G.dw i).Holds (D.drift a y i)
  dx : ∀ i, (G.dx i).Holds ((D.X a).grad y i)
  dz : ∀ i, (G.dz i).Holds (D.α.sin.grad y i)
  du : ∀ i, (G.du i).Holds ((D.U a).grad y i)
  ddw : ∀ i j, (G.ddw i j).Holds ((D.cross a).hess y i j)
  ddx : ∀ i j, (G.ddx i j).Holds ((D.X a).hess y i j)
  ddz : ∀ i j, (G.ddz i j).Holds (D.α.sin.hess y i j)
  ddu : ∀ i j, (G.ddu i j).Holds ((D.U a).hess y i j)

namespace Geometry
variable (G : Geometry)

def rate (P : Partials Interval) (i : Pair) :=
  (P.c.mul (G.dc i)).add (P.w.mul (G.dw i))

def movement (P : Partials Interval) (i : Pair) :=
  (P.x.mul (G.dx i)).add (G.rate P i)

def grad (B : Triple (Partials Interval)) (P : Partials Interval) (i : Pair) :=
  ((G.movement P i).add (B.lat.v.mul (G.dz i))).add (B.axis.v.mul (G.du i))

def slope (B : Triple (Partials Interval)) (P : Partials Interval) (i : Pair) :=
  (((P.cx.mul (G.dc i)).add (P.wx.mul (G.dw i))).add
    (B.lat.x.mul (G.dz i))).add (B.axis.x.mul (G.du i))

def extra (P : Partials Interval) (V : Vector) (M : Matrix) (i j : Pair) :=
  ((P.v.mul (M i j)).add ((G.rate P i).mul (V j))).add ((G.rate P j).mul (V i))

def hess (B : Triple (Partials Interval)) (P : Partials Interval) (i j : Pair) :=
  let x := ((P.xx.mul (G.dx i)).mul (G.dx j)).add (P.x.mul (G.ddx i j))
  let y := (x.add ((G.slope B P i).mul (G.dx j))).add ((G.slope B P j).mul (G.dx i))
  let z := (y.add (G.extra B.lat G.dz G.ddz i j)).add (G.extra B.axis G.du G.ddu i j)
  z.add (P.w.mul (G.ddw i j))

end Geometry
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
