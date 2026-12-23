import N18.Radial.ChartFastBand

namespace N18.Radial.Fast


structure Enclosure where
  v : Word
  g : Vector
  h : Matrix

namespace Geometry
variable (G : Geometry)

def rate (P : Partials) (i : Pair) :=
  (P.c.prod (G.dc i)).add (P.w.prod (G.dw i))

def movement (P : Partials) (i : Pair) :=
  (P.x.prod (G.dx i)).add (G.rate P i)

def grad (B : Triple (Partials)) (P : Partials) (i : Pair) :=
  ((G.movement P i).add (B.lat.v.prod (G.dz i))).add (B.axis.v.prod (G.du i))

def slope (B : Triple (Partials)) (P : Partials) (i : Pair) :=
  (((P.cx.prod (G.dc i)).add (P.wx.prod (G.dw i))).add
    (B.lat.x.prod (G.dz i))).add (B.axis.x.prod (G.du i))

def extra (P : Partials) (V : Vector) (M : Matrix) (i j : Pair) :=
  ((P.v.prod (M i j)).add ((G.rate P i).prod (V j))).add ((G.rate P j).prod (V i))

def hess (B : Triple (Partials)) (P : Partials) (i j : Pair) :=
  let x := ((P.xx.prod (G.dx i)).prod (G.dx j)).add (P.x.prod (G.ddx i j))
  let y := (x.add ((G.slope B P i).prod (G.dx j))).add ((G.slope B P j).prod (G.dx i))
  let z := (y.add (G.extra B.lat G.dz G.ddz i j)).add (G.extra B.axis G.du G.ddu i j)
  z.add (P.w.prod (G.ddw i j))

def bound (A : Triple Library) (l : Lookup) :=
  let B := A.sample l
  let P := B.bounds G.z G.u
  Enclosure.mk P.v (G.grad B P) (G.hess B P)

end Geometry

structure Sample where
  x : Word
  u : Word
  g : Geometry
  atVertex : Lookup
  nearVertex : Lookup

def sample (A : Anchor) (W : Sizes) (a : Bool) (d : Word) (p : Attitude) (r : Word) :=
  let x := A.project p
  let G := (A.band W a p x r).geometry a
  Sample.mk x p.u G (lookup d A.c (A.t.flip a) x) (lookup d G.c G.w G.x)

def Sample.value (s : Sample) (A : Triple Library) (z : Word) :=
  A.value s.atVertex z s.u

def Sample.bound (s : Sample) (A : Triple Library) := s.g.bound A s.nearVertex

end N18.Radial.Fast
