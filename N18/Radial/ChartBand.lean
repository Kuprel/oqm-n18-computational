import N18.Radial.ChartNearProjection

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


structure Band where
  w : Sizes
  c : Interval
  t : Interval
  z : Interval
  l : Interval
  y : Interval
  r : Interval
  p : Interval
  g : Interval
  ig : Interval
  inv : Interval
  u : Interval
  H : Interval
  x : Interval

structure Band.Holds (B : Band) (D : Zone) (a : Bool) (v : Point) : Prop where
  w : B.w.Holds D
  c : B.c.Holds (D.c.val v)
  t : B.t.Holds (D.t.val v)
  z : B.z.Holds (D.α.sin.val v)
  l : B.l.Holds (D.α.cos.val v)
  y : B.y.Holds (D.φ.cos.val v)
  r : B.r.Holds (D.R.val v)
  p : B.p.Holds (D.φ.sin.val v)
  g : B.g.Holds (D.root.val v)
  ig : B.ig.Holds (D.root.val v)⁻¹
  inv : B.inv.Holds ((D.denom a).val v)⁻¹
  u : B.u.Holds ((D.U a).val v)
  H : B.H.Holds ((D.H a).val v)
  x : B.x.Holds ((D.X a).val v)

def Anchor.band (A : Anchor) (W : Sizes) (a : Bool) : Band :=
  let J := A.wide W
  let g := J.G
  ⟨W,J.c,J.t,J.z,J.l,J.y,A.cosine W,A.sine W,g,g.positive,J.inv a,
    A.nearU W a,A.nearH W a,A.nearX W a⟩

theorem Anchor.Holds.band {A : Anchor} {W : Sizes} {D : Zone} {v y : Point}
    (b : A.Holds D v) (s : W.Holds D) (h : D.Narrow)
    (hv : v ∈ cube Pair) (hy : y ∈ cube Pair) (a : Bool) :
    (A.band W a).Holds D a y := by
  have j := b.wide s h hv hy
  have g := j.G h hy
  have hg : 93/100 ≤ D.root.val y := by
    nlinarith only [D.root_low h hy,D.root_pos h.good hy]
  exact ⟨s,j.c,j.t,j.z,j.l,j.y,b.cosine s hv hy,b.sine s hv hy,g,g.positive hg,
    j.inv a h hy,b.nearU s h hv hy a,b.nearH s h hv hy a,b.nearX s h hv hy a⟩

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
