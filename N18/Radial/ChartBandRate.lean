import N18.Radial.ChartBandBase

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


def off := B.t.flip a
def drift (i : Pair) := (B.c.flip a).mul (B.dt i)
def den (i : Pair) := ((B.w.dc i).mul (B.off a)).add (B.drift a i)
def cross (i j : Pair) :=
  let p := ((B.w.dc i).mul (B.w.dt j)).add ((B.w.dc j).mul (B.w.dt i))
  ((B.r.mul p).sub ((B.c.mul B.t).mul ((B.w.dt i).mul (B.w.dt j)))).flip a
def speed (i : Pair) :=
  (((((B.r.flip a).mul (B.w.dc i)).mul B.ig).add (B.g.mul (B.w.dt i))).mul B.inv)
def du (i : Pair) := B.H.mul (B.speed a i)
def dh (i : Pair) := B.u.opp.mul (B.speed a i)

variable {B a} {D : Zone} {y : Point} (b : B.Holds D a y)
    (h : D.Good) (hy : y ∈ cube Pair)

include b

theorem Holds.off : (B.off a).Holds (D.offset a y) := b.t.flip a

theorem Holds.drift (i : Pair) : (B.drift a i).Holds (D.drift a y i) :=
  (b.c.flip a).mul (b.dt i)

theorem Holds.den (i : Pair) : (B.den a i).Holds ((D.denom a).grad y i) := by
  rw [D.denom_grad]
  exact ((b.w.dc y i).mul b.off).add (b.drift i)

theorem Holds.cross (i j : Pair) : (B.cross a i j).Holds ((D.cross a).hess y i j) := by
  rw [D.cross_hess]
  have p := ((b.w.dc y i).mul (b.w.dt y j)).add ((b.w.dc y j).mul (b.w.dt y i))
  exact ((b.r.mul p).sub ((b.c.mul b.t).mul ((b.w.dt y i).mul (b.w.dt y j)))).flip a

theorem Holds.speed (i : Pair) : (B.speed a i).Holds (D.speed a y i) := by
  rw [Zone.speed,div_eq_mul_inv,div_eq_mul_inv]
  exact ((((b.r.flip a).mul (b.w.dc y i)).mul b.ig).add (b.g.mul (b.w.dt y i))).mul b.inv

include h hy

theorem Holds.du (i : Pair) : (B.du a i).Holds ((D.U a).grad y i) := by
  rw [D.U_grad a h hy]
  exact b.H.mul (b.speed i)

theorem Holds.dh (i : Pair) : (B.dh a i).Holds ((D.H a).grad y i) := by
  rw [D.H_grad a h hy]
  exact b.u.opp.mul (b.speed i)

end Band
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
