import N18.Radial.ChartCostFormula

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


open Chart.Lattice
open Mesh (rad)


open Bank
open N18.Interpolation.LabelLaw.Ball.Offers (Patch)


namespace Formula
variable (F : Formula) (A : Anchor) (W : Sizes) (g : Pair)

def value (a : Bool) := (A.value a (F.select g.1) F.inv).flip g.2
def bounded (a : Bool) := A.bound W a (F.select g.1) F.inv g.2

def upper := Enclosure.bill (F.value A g) + (Enclosure.demand (F.bounded A W g)).fine

def lower (i : Fin 13) (δ : ℤ) :=
  let R := F.rates g i
  let m := (R.val A).a - Enclosure.bill (F.value A g)
  ((Enclosure.demand (F.bounded A W g)).sub (R.bound A W)).bottom m δ

variable {F A W} {D : Zone} {v : Box.Point} {q : Ball.Data} {d : ℚ} {ps : List Patch}
    (b : F.Holds D.u q d ps) (h : A.Holds D v) (w : W.Holds D)
    (e : D.Narrow) (hv : v ∈ cube Pair)

include b h e hv

theorem Holds.value (a : Bool) :
    (F.value A g a).Holds ((D.signed q d g.1 g.2 a).val v) := by
  rw [Formula.value,b.select]
  exact h.signed e hv a b.inv q g.1 g.2

include w

theorem Holds.bounded (a : Bool) :
    (F.bounded A W g a).Contains (D.signed q d g.1 g.2 a) := by
  rw [Formula.bounded,b.select]
  exact h.bound w e hv a b.inv q g.1 g.2

end Formula
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
