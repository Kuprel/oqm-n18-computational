import N18.Radial.ChartTwinLinear

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Balance
open Box Real


open Fixed


open Fixed.Interval
open Fixed.Series (guardBits coefficient coefficient_ok encode encode_ok full full_ok evaluate evaluate_ok truncate truncate_ok rebase rebase_ok mapHalf zoom zoom_ok)


namespace Twin

def pay (C : Context) (A B : Amount) (K Z T : Interval) :=
  ends K fun k => ends Z fun z => ends T fun t =>
    below (coefficient C.margin) (excess C A B k z t)

theorem pay_ok {C : Context} {A B : Amount} {K Z T : Interval}
    {x r y u k z t : ℝ} (a : A.Holds C x r) (b : B.Holds C y u)
    (hk : K.Holds k) (hz : Z.Holds z) (ht : T.Holds t)
    (h : pay C A B K Z T = true) :
    (C.margin:ℝ) ≤ surplus C x r y u k z t := by
  unfold pay at h
  apply ends_ok hk h (linear_k C x r y u z t)
  intro i hi
  apply ends_ok hz hi (linear_z C x r y u (real i) t)
  intro j hj
  apply ends_ok ht hj (linear_t C x r y u (real i) (real j))
  intro l hl
  exact below_ok hl (coefficient_ok _) (excess_ok a b (point_ok _) (point_ok _) (point_ok _))

def node (C : Context) (F : Tables) (K Z X Y : Interval) :=
  let B := (coefficient C.d).mul K
  let T := angle B Z X
  deny C.b X || deny C.b Y || miss B Z T X Y ||
    pay C (F.read C.b X) (F.read C.b Y) K Z T

structure Instance (C : Context) (k z t x r y u : ℝ) : Prop where
  s : C.s = false
  xProj : Project (C.d*k) z t x r
  yProj : Project (C.d*k) z (-t) y u
  px : C.positive x
  py : C.positive y
  relation : Pairing (C.d*k) z t x y

theorem node_ok {C : Context} {k z t x r y u : ℝ} (w : Instance C k z t x r y u)
    {K Z X Y : Interval} (hk : K.Holds k) (hz : Z.Holds z) (hx : X.Holds x)
    (hy : Y.Holds y) (h : node C (tables C) K Z X Y = true) :
    (C.margin:ℝ) ≤ surplus C x r y u k z t := by
  have hc := (coefficient_ok C.d).mul hk
  have ht := angle_ok w.xProj hc hz hx
  simp only [node,can_feed w.s hx w.px,can_feed w.s hy w.py,
    miss_no w.relation hc hz ht hx hy,Bool.false_or] at h
  exact pay_ok (read_ok w.s r hx w.xProj.coord) (read_ok w.s u hy w.yProj.coord) hk hz ht h

end Twin
end Chart.Balance
end
end N18.Interpolation.LabelLaw.Ball
