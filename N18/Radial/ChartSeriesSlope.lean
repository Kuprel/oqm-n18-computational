import N18.Radial.ChartSeriesSpan

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


structure Values where
  mix : Interval
  dest : Interval

def Duo.lookup (t : Duo) (fine : Bool) (D C W X : Interval) : Values :=
  let l := t.base.query fine X
  let r := t.dest.query fine X
  ⟨span D C W l r,r⟩

def Values.Holds (V : Values) (d c w x : ℝ) (p q : Power.P) :=
  V.mix.Holds (affine d c w (Power.val x p) (Power.val x q)) ∧ V.dest.Holds (Power.val x q)

def slope (d : ℚ) (p q : Power.P) := fromPower (Power.scale d⁻¹ (Power.sub q p))

def adjust (S : Table) (V : Values) (W X : Interval) :=
  (S.query false X).add (W.mul V.dest)

variable {D C W X : Interval} {d c w x : ℝ}

theorem lookup_ok (p q : Power.P) (fine : Bool)
    (hd : D.Holds d⁻¹) (hc : C.Holds c) (hw : W.Holds w) (hx : X.Holds x)
    (hr : x ∈ Icc (-1:ℝ) 1) :
    ((pair p q).lookup fine D C W X).Holds d c w x p q :=
  ⟨span_ok hd hc hw ((fromPower_ok p).query fine hx hr)
    ((fromPower_ok q).query fine hx hr),(fromPower_ok q).query fine hx hr⟩

theorem adjust_ok {p q : Power.P} {V : Values} {e : ℚ}
    (hv : V.Holds e c w x p q) (hw : W.Holds w)
    (hx : X.Holds x) (hr : x ∈ Icc (-1:ℝ) 1) :
    (adjust (slope e p q) V W X).Holds
      ((Power.val x q-Power.val x p)/(e:ℝ) + w*Power.val x q) := by
  have a := (fromPower_ok (Power.scale e⁻¹ (Power.sub q p))).query false hx hr
  rw [Power.val_scale,Power.val_sub,Rat.cast_inv,mul_comm,← div_eq_mul_inv] at a
  exact a.add (hw.mul hv.2)

end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
