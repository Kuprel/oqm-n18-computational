import N18.Radial.ChartMidOuterPlans

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


open MidCalc

namespace OuterSample

def chain (stop : ℤ) : ℤ → List (Whole.Part mesh 23 24) → Bool
  | r,[] => decide (stop ≤ r)
  | r,p::ps => decide (p.a-p.d ≤ r ∧ 0 ≤ p.scalar) && chain stop (p.a+p.d) ps

def shape (g : Geometry) (P : Whole.Plan mesh 23 24) :=
  decide (0 < P.model.bound) && P.model.okay g && P.model.radius g &&
    chain P.model.bound 0 P.left && chain P.model.bound 0 P.right

def fits :=
  let g := Shelf.geometry Shelf.labels site
  plans.all (shape g)

theorem fits_ok : fits := by native_decide

end OuterSample

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
