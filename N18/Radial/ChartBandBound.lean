import N18.Radial.ChartBandProjection

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


def Band.geometry (B : Band) (a : Bool) : Geometry where
  c := B.c
  w := B.off a
  x := B.x
  z := B.z
  u := B.u
  dc := B.w.dc
  dw := B.drift a
  dx := B.dx a
  dz := B.dz
  du := B.du a
  ddw := B.cross a
  ddx := B.ddx a
  ddz := B.ddz
  ddu := B.ddu a

theorem Band.Holds.geometry {B : Band} {a : Bool} {D : Zone} {y : Point}
    (b : B.Holds D a y) (h : D.Good) (hy : y ∈ cube Pair) :
    (B.geometry a).Holds D a y :=
  ⟨b.c,b.off,b.x,b.z,b.u,b.w.dc y,b.drift,b.dx h hy,b.dz,b.du h hy,
    b.cross,b.ddx h hy,b.ddz,b.ddu h hy⟩

namespace Anchor

def bound (A : Anchor) (W : Sizes) (a : Bool) (T : Triple Library) (L : Interval) (k : Bool) :=
  (((A.band W a).geometry a).bound T L).signed k

theorem Holds.bound {A : Anchor} {W : Sizes} {D : Zone} {v : Point}
    (b : A.Holds D v) (s : W.Holds D) (h : D.Narrow)
    (hv : v ∈ cube Pair) (a : Bool) {e : ℚ} {L : Interval} (hd : L.Holds (e:ℝ)⁻¹)
    (q : Ball.Data) (f k : Bool) :
    (A.bound W a (Triple.catalog e (Three.ofData (source D.u) f) (Three.ofData q f)) L k).Contains
      (D.signed q e f k a) := by
  intro y hy
  have g := (b.band s h hv hy a).geometry h.good hy
  exact (g.bound hd _ _ (D.X_mem a h.good hy)).signed k

end Anchor
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
