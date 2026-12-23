import N18.Radial.ChartSeriesGeometry

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


namespace Geometry
variable {G : Geometry} {D : Zone} {a : Bool} {y : Point} (h : G.Holds D a y)
    {B : Triple (Partials Interval)} {b : Triple (Partials ℝ)}
    {P : Partials Interval} {p : Partials ℝ}

include h

theorem Holds.rate (hp : P.Holds p) (i : Pair) :
    (G.rate P i).Holds (D.biasPart a p y i) :=
  (hp.c.mul (h.dc i)).add (hp.w.mul (h.dw i))

theorem Holds.movement (hp : P.Holds p) (i : Pair) :
    (G.movement P i).Holds (D.motion a p y i) :=
  (hp.x.mul (h.dx i)).add (h.rate hp i)

theorem Holds.grad (hb : B.Holds b) (hp : P.Holds (D.group a b y)) (i : Pair) :
    (G.grad B P i).Holds (D.grad a b y i) :=
  ((h.movement hp i).add (hb.lat.v.mul (h.dz i))).add (hb.axis.v.mul (h.du i))

theorem Holds.slope (hb : B.Holds b) (hp : P.Holds (D.group a b y)) (i : Pair) :
    (G.slope B P i).Holds (D.slope a b y i) :=
  (((hp.cx.mul (h.dc i)).add (hp.wx.mul (h.dw i))).add
    (hb.lat.x.mul (h.dz i))).add (hb.axis.x.mul (h.du i))

theorem Holds.extra {V : Vector} {M : Matrix} {F : Jet} (hp : P.Holds p)
    (hv : ∀ i, (V i).Holds (F.grad y i)) (hm : ∀ i j, (M i j).Holds (F.hess y i j))
    (i j : Pair) : (G.extra P V M i j).Holds (D.extra a p F y i j) :=
  ((hp.v.mul (hm i j)).add ((h.rate hp i).mul (hv j))).add ((h.rate hp j).mul (hv i))

theorem Holds.hess (hb : B.Holds b) (hp : P.Holds (D.group a b y)) (i j : Pair) :
    (G.hess B P i j).Holds (D.hess a b y i j) := by
  have u := ((hp.xx.mul (h.dx i)).mul (h.dx j)).add (hp.x.mul (h.ddx i j))
  have v := (u.add ((h.slope hb hp i).mul (h.dx j))).add ((h.slope hb hp j).mul (h.dx i))
  have w := (v.add (h.extra hb.lat h.dz h.ddz i j)).add (h.extra hb.axis h.du h.ddu i j)
  exact w.add (hp.w.mul (h.ddw i j))

end Geometry
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
