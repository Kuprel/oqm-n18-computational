import N18.Radial.ChartCurvatureSpan

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

structure Rect where
  d : Interval
  c : Interval
  t : Interval
  s : Interval

namespace Rect
open Real

variable (X : Rect) (a tilt : Bool)
def eps (a : Bool) := if a then one else one.opp
def rad := (one.sub (X.c.mul X.c)).sqrt0
def divisor := one.add (((eps a).mul X.c).mul X.t)
def height := (X.c.add ((eps a).mul X.t)).divide (X.divisor a)
def lateral := (X.rad.mul X.s).divide (X.divisor a)

def rate :=
  if tilt then ((eps a).mul X.rad).divide (X.divisor a)
  else X.s.divide (X.rad.mul (X.divisor a))

def changeRate :=
  if tilt then ((X.rad.mul X.c).mul X.s).opp.divide ((X.divisor a).mul (X.divisor a))
  else (X.rate a false).mul
    ((X.c.divide (X.rad.mul X.rad)).sub (((eps a).mul X.t).divide (X.divisor a)))

def amplitude (b : Bool) : Triple :=
  let k := X.c.divide X.d
  let e := (eps a).mul X.c
  let l := one.divide X.d
  if b then
    ⟨k.mul (one.add (((eps a).mul X.d).mul X.t)),
      if tilt then e.mul X.s else l.add ((eps a).mul X.t),
      if tilt then (e.mul X.t).opp else zero⟩
  else ⟨one.sub k,if tilt then zero else l.opp,zero⟩

def span : Span :=
  ⟨X.height a,X.lateral a,X.rate a tilt,X.changeRate a tilt,X.amplitude a tilt⟩

def passes : Bool :=
  decide (0 < X.d.a ∧ 0 < (X.divisor a).a ∧
    0 < (X.rad.mul (X.divisor a)).a ∧ 0 < (X.rad.mul X.rad).a ∧
    0 < ((X.divisor a).mul (X.divisor a)).a)

structure Contains (d c y : ℝ) : Prop where
  base : X.d.Holds d
  bias : X.c.Holds c
  sine : X.t.Holds (sin y)
  cosine : X.s.Holds (cos y)
  range : |c| < 1

theorem eps_ok : (eps a).Holds (sign a) := by
  cases a
  · exact one_ok.opp
  · exact one_ok

variable {X} {d c y : ℝ}

theorem Contains.rad (h : X.Contains d c y) : X.rad.Holds (rho c) := by
  unfold rho
  rw [sq]
  exact (one_ok.sub (h.bias.mul h.bias)).sqrt0 (by rw [← sq];exact (sq_pos h.range).le)

theorem Contains.divisor (h : X.Contains d c y) : (X.divisor a).Holds (den a c y) :=
  one_ok.add (((eps_ok a).mul h.bias).mul h.sine)

end Rect

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
