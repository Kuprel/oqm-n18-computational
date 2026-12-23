import N18.Radial.ChartIncRates

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Fixed.Series
open Fixed.Interval


open Box


open Real


open Bank Chart.Lattice N18.Interpolation.LabelLaw.Ball.Offers


namespace Rates
variable (R : Rates) (A : Anchor)

def dz := (R.delta.add (R.change.mul A.c)).mul R.gap
def mix := R.change.mul R.gap
def dc := R.slope.add (R.mix.mul (A.z.sub R.start))
def val := (R.first.add (R.slope.mul A.c)).add ((R.dz A).mul (A.z.sub R.start))

variable {R A} {d : ℝ} {ps : List Patch} {s b : Bool} {k : Fin 13}
    {D : Zone} {y : Point} (r : R.Holds d ps s b k) (h : A.Holds D y)
include r

theorem Holds.mix : R.mix.Holds (Zone.incCZ d ps s b k) := r.change.mul r.gap

include h

theorem Holds.dz : (R.dz A).Holds (Zone.incZ d ps s b k (D.c.val y)) :=
  (r.delta.add (r.change.mul h.c)).mul r.gap

theorem Holds.dc : (R.dc A).Holds (Zone.incC d ps s b k (D.α.sin.val y)) :=
  r.slope.add (r.mix.mul (h.z.sub r.start))

theorem Holds.val : (R.val A).Holds ((D.incidence d ps s b k).val y) := by
  rw [D.inc_val]
  exact (r.first.add (r.slope.mul h.c)).add ((r.dz h).mul (h.z.sub r.start))

end Rates
end Chart.Fixed.Series
end
end N18.Interpolation.LabelLaw.Ball
