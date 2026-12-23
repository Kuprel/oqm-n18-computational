import N18.Radial.ChartMidOuterOrigin
import N18.Radial.ChartMidHint1500
import N18.Radial.ChartMidHint2000
import N18.Radial.ChartMidHint3000
import N18.Radial.ChartMidHint4000
import N18.Radial.ChartMidHint4500
import N18.Radial.ChartMidHint5000
import N18.Radial.ChartMidHint7000
import N18.Radial.ChartMidHint8000
import N18.Radial.ChartMidHint8500
import N18.Radial.ChartMidHint8750
import N18.Radial.ChartMidHint8875

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc
open Chart.Lattice (Layout)

namespace OuterSample

/-- The candidate data use the unreflected hinge. After reflection its
positive and negative support tests exchange places. -/
def mirror {G : Layout} {k m : ℕ} (p : Whole.Part G k m) : Whole.Part G k m :=
  { p with bids := fun i j h s => -p.bids i j h s }

def align {G : Layout} {k m : ℕ} (P : Whole.Plan G k m) : Whole.Plan G k m :=
  if P.dual then { P with left := P.left.map mirror, right := P.right.map mirror } else P

def plans := [plan1500 mesh,
    plan2000 mesh,
    plan3000 mesh,
    plan4000 mesh,
    plan4500 mesh,
    plan5000 mesh,
    plan7000 mesh,
    plan8000 mesh,
    plan8500 mesh,
    plan8750 mesh,
    plan8875 mesh].map align

def checked := Tape.check site 4 mesh (1/5100) 1500 9000 plans

theorem verified (h : checked) : site.Check 1500 9000 (1/5100) := by
  have e := Tape.check_ok valid tables (show 4 ≤ 5 by decide) (ps := plans)
    (η := 1/5100) (a := 1500) (b := 9000) h
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using e

end OuterSample

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
