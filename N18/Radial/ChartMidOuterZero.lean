import N18.Radial.ChartMidOuterPlans

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Mid
open Phase Bank N18.Interpolation.LabelLaw.Ball.Offers N18.Interpolation.Shells Shells.Moment Finset


namespace OuterSample

theorem checked_ok : checked := by native_decide

/-- At zero tilt and the upper outer bias, all eleven mass intervals
are covered by the same certified angular grid. -/
theorem zero : Site.Check ⟨true,false,70000,0⟩ 1500 9000 (1/5100) :=
  verified checked_ok

end OuterSample

end Chart.Mid
end
end N18.Interpolation.LabelLaw.Ball
