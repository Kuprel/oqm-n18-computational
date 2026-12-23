import N18.Radial.ChartSeriesSlope

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box.Poly

structure Partials (A : Type) where
  v : A
  x : A
  xx : A
  c : A
  cx : A
  w : A
  wx : A

def value (d c w x : ℝ) (p q : Power.P) :=
  affine d c w (Power.val x p) (Power.val x q)

def changeRate (d w x : ℝ) (p q : Power.P) :=
  (Power.val x q-Power.val x p)/d + w*Power.val x q

def partials (d c w x : ℝ) (p q : Power.P) : Partials ℝ where
  v := value d c w x p q
  x := value d c w x (diff p) (diff q)
  xx := value d c w x (diff (diff p)) (diff (diff q))
  c := changeRate d w x p q
  cx := changeRate d w x (diff p) (diff q)
  w := Power.val x q
  wx := Power.val x (diff q)

structure Library where
  val : Duo
  dx : Duo
  dxx : Duo
  dc : Table
  dcx : Table

def library (e : ℚ) (p q : Power.P) : Library :=
  ⟨pair p q,pair (diff p) (diff q),pair (diff (diff p)) (diff (diff q)),
    slope e p q,slope e (diff p) (diff q)⟩

def Library.read (A : Library) (D C W X : Interval) : Partials Interval :=
  let u := A.val.lookup false D C W X
  let v := A.dx.lookup false D C W X
  let z := A.dxx.lookup false D C W X
  ⟨u.mix,v.mix,z.mix,adjust A.dc u W X,adjust A.dcx v W X,u.dest,v.dest⟩

structure Partials.Holds (B : Partials Interval) (a : Partials ℝ) : Prop where
  v : B.v.Holds a.v
  x : B.x.Holds a.x
  xx : B.xx.Holds a.xx
  c : B.c.Holds a.c
  cx : B.cx.Holds a.cx
  w : B.w.Holds a.w
  wx : B.wx.Holds a.wx

theorem read_ok (p q : Power.P) {e : ℚ} {D C W X : Interval} {c w x : ℝ}
    (hd : D.Holds (e:ℝ)⁻¹) (hc : C.Holds c) (hw : W.Holds w) (hx : X.Holds x)
    (hr : x ∈ Icc (-1:ℝ) 1) :
    ((library e p q).read D C W X).Holds (partials e c w x p q) := by
  have a := lookup_ok p q false hd hc hw hx hr
  have b := lookup_ok (diff p) (diff q) false hd hc hw hx hr
  have l := lookup_ok (diff (diff p)) (diff (diff q)) false hd hc hw hx hr
  exact ⟨a.1,b.1,l.1,adjust_ok a hw hx hr,adjust_ok b hw hx hr,a.2,b.2⟩

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
