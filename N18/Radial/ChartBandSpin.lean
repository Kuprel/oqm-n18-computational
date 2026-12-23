import N18.Radial.ChartBandCurve

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


namespace Band
variable (B : Band) (a : Bool)


def climb := ((B.u.mul B.l).sub ((B.H.mul B.z).mul B.y)).closer B.x.normal
def turn := ((B.H.opp.mul B.l).mul B.p).closer B.x.normal
def spin := ((B.H.mul B.z).sub ((B.u.mul B.l).mul B.y)).closer B.x.normal
def dx (i : Pair) :=
  ((B.climb.mul (B.w.da i)).add (B.turn.mul (B.w.dp i))).add (B.spin.mul (B.speed a i))

variable {B a} {D : Zone} {y : Point} (b : B.Holds D a y)
    (h : D.Good) (hy : y ∈ cube Pair)

include b

include h hy

theorem Holds.normal : B.x.normal.Holds (√(1-(D.X a).val y^2)) :=
  b.x.normal (abs_le.mpr (D.X_mem a h hy))

theorem Holds.climb : B.climb.Holds (D.climb a y) :=
  ((b.u.mul b.l).sub ((b.H.mul b.z).mul b.y)).closer (b.normal h hy) (D.climb_bound a h hy)

theorem Holds.turn : B.turn.Holds (D.turn a y) :=
  ((b.H.opp.mul b.l).mul b.p).closer (b.normal h hy) (D.turn_bound a h hy)

theorem Holds.spin : B.spin.Holds (D.spin a y) :=
  ((b.H.mul b.z).sub ((b.u.mul b.l).mul b.y)).closer (b.normal h hy) (D.spin_bound a h hy)

theorem Holds.dx (i : Pair) : (B.dx a i).Holds ((D.X a).grad y i) := by
  rw [D.X_grad a h hy]
  exact (((b.climb h hy).mul (b.w.da y i)).add ((b.turn h hy).mul (b.w.dp y i))).add
    ((b.spin h hy).mul (b.speed i))

end Band
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
