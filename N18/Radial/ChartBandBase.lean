import N18.Radial.ChartBand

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


def dt (i : Pair) := B.r.mul (B.w.dt i)
def dr (i : Pair) := B.t.opp.mul (B.w.dt i)
def dz (i : Pair) := B.l.mul (B.w.da i)
def ddt (i j : Pair) := B.t.opp.mul ((B.w.dt i).mul (B.w.dt j))
def ddr (i j : Pair) := B.r.opp.mul ((B.w.dt i).mul (B.w.dt j))
def ddz (i j : Pair) := B.z.opp.mul ((B.w.da i).mul (B.w.da j))
def dg (i : Pair) := (B.c.mul (B.w.dc i)).opp.mul B.ig
def ddg (i j : Pair) :=
  ((B.w.dc i).mul (B.w.dc j)).opp.mul ((B.ig.mul B.ig).mul B.ig)

variable {B a} {D : Zone} {y : Point} (b : B.Holds D a y)
    (h : D.Good) (hy : y ∈ cube Pair)

include b

theorem Holds.dt (i : Pair) : (B.dt i).Holds (D.t.grad y i) :=
  b.r.mul (b.w.dt y i)

theorem Holds.dr (i : Pair) : (B.dr i).Holds (D.R.grad y i) :=
  b.t.opp.mul (b.w.dt y i)

theorem Holds.dz (i : Pair) : (B.dz i).Holds (D.α.sin.grad y i) :=
  b.l.mul (b.w.da y i)

theorem Holds.ddt (i j : Pair) : (B.ddt i j).Holds (D.t.hess y i j) := by
  rw [D.t_hess]
  exact b.t.opp.mul ((b.w.dt y i).mul (b.w.dt y j))

theorem Holds.ddr (i j : Pair) : (B.ddr i j).Holds (D.R.hess y i j) := by
  rw [D.R_hess]
  exact b.r.opp.mul ((b.w.dt y i).mul (b.w.dt y j))

theorem Holds.ddz (i j : Pair) : (B.ddz i j).Holds (D.α.sin.hess y i j) := by
  change (B.ddz i j).Holds (_ + D.α.cos.val y*D.α.hess y i j)
  rw [D.α_flat,mul_zero,add_zero]
  exact b.z.opp.mul ((b.w.da y i).mul (b.w.da y j))

include h hy

theorem Holds.dg (i : Pair) : (B.dg i).Holds (D.root.grad y i) := by
  rw [D.root_grad h hy,div_eq_mul_inv]
  exact (b.c.mul (b.w.dc y i)).opp.mul b.ig

theorem Holds.ddg (i j : Pair) : (B.ddg i j).Holds (D.root.hess y i j) := by
  rw [D.root_hess h hy,div_eq_mul_inv,← inv_pow,pow_succ,pow_two]
  exact ((b.w.dc y i).mul (b.w.dc y j)).opp.mul ((b.ig.mul b.ig).mul b.ig)

end Band
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
