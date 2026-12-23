import N18.Radial.ChartIncValue

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


open Bank Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers


namespace Anchor

def dz (A : Anchor) (W : Sizes) (i : Box.Pair) := A.l.mul (W.da i)
def ddz (A : Anchor) (W : Sizes) (i j : Box.Pair) := A.z.opp.mul ((W.da i).mul (W.da j))

variable {A : Anchor} {W : Sizes} {D : Zone} {y : Point} (b : A.Holds D y) (u : W.Holds D)
include b u

theorem Holds.dz (i : Box.Pair) : (A.dz W i).Holds (D.α.sin.grad y i) :=
  b.l.mul (u.da y i)

theorem Holds.ddz (i j : Box.Pair) : (A.ddz W i j).Holds (D.α.sin.hess y i j) := by
  change (A.ddz W i j).Holds (_ + D.α.cos.val y*D.α.hess y i j)
  rw [D.α_flat,mul_zero,add_zero]
  exact b.z.opp.mul ((u.da y i).mul (u.da y j))

end Anchor

namespace Rates
variable (R : Rates) (A : Anchor) (W : Sizes)

def atAnchor : Enclosure :=
  let x := R.dz A
  let t := R.dc A
  let u := R.mix
  let d := A.dz W
  let c := W.dc
  ⟨R.val A,
    fun i => (x.mul (d i)).add (t.mul (c i)),
    fun i j => (x.mul (A.ddz W i j)).add
      (u.mul (((d i).mul (c j)).add ((d j).mul (c i))))⟩

def bound := R.atAnchor (A.wide W) W

variable {R A W} {d : ℝ} {ps : List Patch} {s b : Bool} {k : Fin 13}
    {D : Zone} {y : Point} (r : R.Holds d ps s b k) (h : A.Holds D y) (w : W.Holds D)

include r h w

theorem Holds.atAnchor : (R.atAnchor A W).Holds (D.incidence d ps s b k) y := by
  refine ⟨r.val h,?_,?_⟩
  · intro i
    rw [D.inc_grad]
    exact ((r.dz h).mul (h.dz w i)).add ((r.dc h).mul (w.dc y i))
  · intro i j
    rw [D.inc_hess]
    exact ((r.dz h).mul (h.ddz w i j)).add
      (r.mix.mul (((h.dz w i).mul (w.dc y j)).add ((h.dz w j).mul (w.dc y i))))

theorem Holds.bound (e : D.Narrow) (hy : y ∈ cube Box.Pair) :
    (R.bound A W).Contains (D.incidence d ps s b k) :=
  fun _ hz => r.atAnchor (h.wide w e hy hz) w

end Rates
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
