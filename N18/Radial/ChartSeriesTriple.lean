import N18.Radial.ChartSeriesJet

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


structure Triple (A : Type) where
  base : A
  lat : A
  axis : A

namespace Triple

def joined (p : Triple (Partials ℝ)) (z u : ℝ) (f : Partials ℝ → ℝ) :=
  f p.base + z*f p.lat + u*f p.axis

def hull (p : Triple (Partials Interval)) (z u : Interval) (f : Partials Interval → Interval) :=
  ((f p.base).add (z.mul (f p.lat))).add (u.mul (f p.axis))

def join (p : Triple (Partials ℝ)) (z u : ℝ) : Partials ℝ :=
  ⟨p.joined z u Partials.v,p.joined z u Partials.x,p.joined z u Partials.xx,
   p.joined z u Partials.c,p.joined z u Partials.cx,p.joined z u Partials.w,
   p.joined z u Partials.wx⟩

def bounds (p : Triple (Partials Interval)) (z u : Interval) : Partials Interval :=
  ⟨p.hull z u Partials.v,p.hull z u Partials.x,p.hull z u Partials.xx,
   p.hull z u Partials.c,p.hull z u Partials.cx,p.hull z u Partials.w,
   p.hull z u Partials.wx⟩

structure Holds (B : Triple (Partials Interval)) (p : Triple (Partials ℝ)) : Prop where
  base : B.base.Holds p.base
  lat : B.lat.Holds p.lat
  axis : B.axis.Holds p.axis

variable {B : Triple (Partials Interval)} {p : Triple (Partials ℝ)}
    {Z U : Interval} {z u : ℝ}

theorem Holds.bounds (h : B.Holds p) (hz : Z.Holds z) (hu : U.Holds u) :
    (B.bounds Z U).Holds (p.join z u) :=
  ⟨(h.base.v.add (hz.mul h.lat.v)).add (hu.mul h.axis.v),
   (h.base.x.add (hz.mul h.lat.x)).add (hu.mul h.axis.x),
   (h.base.xx.add (hz.mul h.lat.xx)).add (hu.mul h.axis.xx),
   (h.base.c.add (hz.mul h.lat.c)).add (hu.mul h.axis.c),
   (h.base.cx.add (hz.mul h.lat.cx)).add (hu.mul h.axis.cx),
   (h.base.w.add (hz.mul h.lat.w)).add (hu.mul h.axis.w),
   (h.base.wx.add (hz.mul h.lat.wx)).add (hu.mul h.axis.wx)⟩

def catalog (d : ℚ) (p q : Box.Three) : Triple Library :=
  ⟨library d p.base q.base,library d p.lat q.lat,library d p.axis q.axis⟩

def parts (d c w x : ℝ) (p q : Box.Three) : Triple (Partials ℝ) :=
  ⟨partials d c w x p.base q.base,partials d c w x p.lat q.lat,
    partials d c w x p.axis q.axis⟩

def sample (A : Triple Library) (D C W X : Interval) : Triple (Partials Interval) :=
  ⟨A.base.read D C W X,A.lat.read D C W X,A.axis.read D C W X⟩

theorem sample_ok (p q : Box.Three) {e : ℚ} {D C W X : Interval} {c w x : ℝ}
    (hd : D.Holds (e:ℝ)⁻¹) (hc : C.Holds c) (hw : W.Holds w) (hx : X.Holds x)
    (hr : x ∈ Icc (-1:ℝ) 1) :
    ((catalog e p q).sample D C W X).Holds (parts e c w x p q) :=
  ⟨read_ok _ _ hd hc hw hx hr,read_ok _ _ hd hc hw hx hr,read_ok _ _ hd hc hw hx hr⟩

end Triple
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
