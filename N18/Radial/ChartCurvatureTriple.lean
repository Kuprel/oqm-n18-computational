import N18.Radial.ChartCurvatureBound

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature
open Power

open Fixed

def zero : Interval := Interval.block 0
def one : Interval := Interval.block 1
def two : Interval := Interval.block 2

theorem zero_ok : zero.Holds 0 := by simpa using! Interval.block_ok 0
theorem one_ok : one.Holds 1 := by simpa using! Interval.block_ok 1
theorem two_ok : two.Holds 2 := by simpa using! Interval.block_ok 2

structure Triple where
  f : Interval
  g : Interval
  k : Interval

namespace Triple
def Covers (A : Triple) (m : Two) := A.f.Holds m.f ∧ A.g.Holds m.g ∧ A.k.Holds m.k

def mul (A B : Triple) : Triple :=
  ⟨A.f.mul B.f,(A.g.mul B.f).add (A.f.mul B.g),
   ((A.k.mul B.f).add ((two.mul A.g).mul B.g)).add (A.f.mul B.k)⟩

def moving (h w v r : Interval) : Triple :=
  ⟨h,v.mul w,(r.mul w).sub ((v.mul v).mul h)⟩

def pack (A : Triple) (v r : Interval) : Fin 3 → Interval :=
  ![A.k,((two.mul A.g).mul v).add (A.f.mul r),(A.f.mul v).mul v]

variable {A B : Triple} {m n : Two} {H W V R : Interval} {h w v r : ℝ}

theorem Covers.mul (ha : A.Covers m) (hb : B.Covers n) : (A.mul B).Covers (m.mul n) :=
  ⟨ha.1.mul hb.1,(ha.2.1.mul hb.1).add (ha.1.mul hb.2.1),
    ((ha.2.2.mul hb.1).add ((two_ok.mul ha.2.1).mul hb.2.1)).add (ha.1.mul hb.2.2)⟩

theorem moving_ok (a : H.Holds h) (b : W.Holds w) (c : V.Holds v) (d : R.Holds r) :
    (moving H W V R).Covers (Two.moving h w v r) :=
  ⟨a,c.mul b,(d.mul b).sub ((c.mul c).mul a)⟩

theorem Covers.pack (ha : A.Covers m) (c : V.Holds v) (d : R.Holds r) (i : Fin 3) :
    (A.pack V R i).Holds (m.pack v r i) := by
  fin_cases i
  · exact ha.2.2
  · exact ((two_ok.mul ha.2.1).mul c).add (ha.1.mul d)
  · exact (ha.1.mul c).mul c

end Triple

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
