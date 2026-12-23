import N18.Radial.ChartPeelRound
import N18.Radial.ChartTinyFeatures
import N18.Radial.ChartTinyDrift

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Peel
open Tiny Mesh Bank Finset


open Fixed

def unitQ (x : ℤ) : ℚ := (x : ℚ)/unit

@[simp] theorem unitQ_real (x : ℤ) : (unitQ x : ℝ) = real x := by
  simp only [unitQ,real,Rat.cast_div,Rat.cast_intCast]

def betweenQ (l u : ℚ) : Interval :=
  ⟨(Fixed.Series.coefficient l).a,(Fixed.Series.coefficient u).b⟩

theorem betweenQ_holds {y : ℝ} {l u : ℚ} (hy : y ∈ Icc (l:ℝ) u) :
    (betweenQ l u).Holds y :=
  ⟨(Fixed.Series.coefficient_ok l).1.trans hy.1,hy.2.trans (Fixed.Series.coefficient_ok u).2⟩

/-- Slope tables and parameter bounds are shared over an entire rectangle. -/
structure BoxData where
  bias : Interval
  tilt : Interval
  inv : Interval
  fst : Tiny.Circle → Slopes
  snd : Tiny.Circle → Slopes

namespace BoxData
variable (D : BoxData) (B : Tiny.Panel) (l u : ℚ)

structure Good (Q : Scenario) : Prop where
  c : D.bias.Holds Q.T.c
  t : D.tilt.Holds Q.T.t
  d : D.inv.Holds Q.step⁻¹
  left : ∀ C, D.fst C = Slopes.pack C (Source.first Q.T.t).data
  right : ∀ C, D.snd C = Slopes.pack C Q.P.data

def frame := B.window D.bias D.tilt (betweenQ l u)

def lower (W : Window) (C : Tiny.Circle) : ℚ :=
  let a b := unitQ (W.slope (D.fst C) (D.snd C) C b D.inv).a
  min (a true) (a false)

def offset (W : Window) (B : Tiny.Panel) : ℚ := unitQ (W.offset B.ring.C B.ring.b).a

def caps (W : Window) (B : Tiny.Panel) (i : Axis) : ℚ :=
  max 0 (unitQ (W.feature i B.ring.C.straight B.ring.b).b)

def panelWeight (W : Window) (B : Tiny.Panel) : ℚ := unitQ W.ik.b / 2^B.n

variable {D B l u} {Q : Scenario} {x : Table} {v : Axis → ℝ}

theorem Good.frame (a : D.Good Q) (g : B.good)
    (hx : x ∈ target Q B v l u) :
    (D.frame B l u).Holds Q.T x.1.1 :=
  B.holds g a.c a.t (betweenQ_holds hx.1.2.1) hx.1.2.2

theorem Good.lower (a : D.Good Q) {W : Window} {R : Frame}
    (w : W.Holds Q.T R) (hR : Interior R) (C : Tiny.Circle) (b : Bool) :
    (D.lower W C:ℝ) ≤ Q.T.rate C R b Q.P Q.step := by
  have h := (w.slope hR C b Q.P a.d).1
  simp only [BoxData.lower,a.left,a.right,Rat.cast_min,unitQ_real]
  cases b
  · exact (min_le_right _ _).trans h
  exact (min_le_left _ _).trans h

theorem caps_ok {W : Window} (w : W.Holds Q.T x.1.1) (hR : Interior x.1.1)
    (e : x = Offers.tag B.ring.C.straight B.ring.b x.1.1) (i : Axis) :
    mark i x ≤ (caps W B i : ℝ) := by
  have h := (w.feature hR i B.ring.C.straight B.ring.b).2
  rw [← e] at h
  simp only [caps,Rat.cast_max,Rat.cast_zero,unitQ_real]
  exact h.trans (le_max_right _ _)
end BoxData

end Chart.Peel
end
end N18.Interpolation.LabelLaw.Ball
