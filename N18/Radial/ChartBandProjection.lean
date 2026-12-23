import N18.Radial.ChartBandSpin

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


def spatial (i j : Pair) :=
  let da := B.w.da
  let dp := B.w.dp
  let u := B.x.opp.mul ((da i).mul (da j))
  let v := ((B.H.mul B.z).mul B.p).mul (((da i).mul (dp j)).add ((da j).mul (dp i)))
  (u.add v).sub (((B.H.mul B.l).mul B.y).mul ((dp i).mul (dp j)))

def middle (i : Pair) :=
  let u := (B.H.mul B.l).add ((B.u.mul B.z).mul B.y)
  (u.mul (B.w.da i)).add (((B.u.mul B.l).mul B.p).mul (B.w.dp i))

def axial (i j : Pair) :=
  ((B.ddu a i j).mul B.z).add (((B.ddh a i j).mul B.l).mul B.y)

def ddx (i j : Pair) :=
  let u := (B.spatial i j).add ((B.middle i).mul (B.speed a j))
  (u.add ((B.middle j).mul (B.speed a i))).add (B.axial a i j)

variable {B a} {D : Zone} {y : Point} (b : B.Holds D a y)
    (h : D.Good) (hy : y ∈ cube Pair)

include b

theorem Holds.spatial (i j : Pair) : (B.spatial i j).Holds (D.spatial a y i j) := by
  have da := b.w.da y
  have dp := b.w.dp y
  have u := b.x.opp.mul ((da i).mul (da j))
  have v := ((b.H.mul b.z).mul b.p).mul (((da i).mul (dp j)).add ((da j).mul (dp i)))
  exact (u.add v).sub (((b.H.mul b.l).mul b.y).mul ((dp i).mul (dp j)))

theorem Holds.middle (i : Pair) : (B.middle i).Holds (D.middle a y i) := by
  have e := (b.H.mul b.l).add ((b.u.mul b.z).mul b.y)
  exact (e.mul (b.w.da y i)).add (((b.u.mul b.l).mul b.p).mul (b.w.dp y i))

include h hy

theorem Holds.axial (i j : Pair) : (B.axial a i j).Holds (D.axialTerm a y i j) :=
  ((b.ddu h hy i j).mul b.z).add (((b.ddh h hy i j).mul b.l).mul b.y)

theorem Holds.ddx (i j : Pair) : (B.ddx a i j).Holds ((D.X a).hess y i j) := by
  rw [D.X_hess a h hy]
  have u := (b.spatial i j).add ((b.middle i).mul (b.speed j))
  exact (u.add ((b.middle j).mul (b.speed i))).add (b.axial h hy i j)

end Band
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
