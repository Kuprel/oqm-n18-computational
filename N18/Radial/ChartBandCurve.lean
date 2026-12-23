import N18.Radial.ChartBandRate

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


def bend (i j : Pair) :=
  let A := ((B.ddg i j).mul B.r).add ((B.dg i).mul (B.dr j))
  ((A.add ((B.dg j).mul (B.dr i))).add (B.g.mul (B.ddr i j))).flip a

def curve (A : Interval) (g : Vector) (i j : Pair) (n : Interval) :=
  (((n.sub (A.mul (B.cross a i j))).sub ((g i).mul (B.den a j))).sub
    ((g j).mul (B.den a i))).mul B.inv

def ddu (i j : Pair) := B.curve a B.u (B.du a) i j ((B.ddt i j).flip a)
def ddh (i j : Pair) := B.curve a B.H (B.dh a) i j (B.bend a i j)

variable {B a} {D : Zone} {y : Point} (b : B.Holds D a y)
    (h : D.Good) (hy : y ∈ cube Pair)

include b

theorem Holds.curve {A : Interval} {g : Vector} {F : Jet} (p : A.Holds (F.val y))
    (q : ∀ i, (g i).Holds (F.grad y i)) (i j : Pair) {N : Interval} {n : ℝ}
    (r : N.Holds n) : (B.curve a A g i j N).Holds (D.curve a F y i j n) := by
  rw [Zone.curve,div_eq_mul_inv]
  exact (((r.sub (p.mul (b.cross i j))).sub ((q i).mul (b.den j))).sub
    ((q j).mul (b.den i))).mul b.inv

include h hy

theorem Holds.bend (i j : Pair) : (B.bend a i j).Holds (D.bend a y i j) := by
  have e := ((b.ddg h hy i j).mul b.r).add ((b.dg h hy i).mul (b.dr j))
  exact ((e.add ((b.dg h hy j).mul (b.dr i))).add (b.g.mul (b.ddr i j))).flip a

theorem Holds.ddu (i j : Pair) : (B.ddu a i j).Holds ((D.U a).hess y i j) := by
  rw [D.U_hess a h hy]
  exact b.curve b.u (b.du h hy) i j ((b.ddt i j).flip a)

theorem Holds.ddh (i j : Pair) : (B.ddh a i j).Holds ((D.H a).hess y i j) := by
  rw [D.H_hess a h hy]
  exact b.curve b.H (b.dh h hy) i j (b.bend h hy i j)

end Band
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
