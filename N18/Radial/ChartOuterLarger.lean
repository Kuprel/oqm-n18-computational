import N18.Radial.ChartCheckedPrices
import N18.Radial.ChartFirstOuter
import N18.Radial.ChartMidCompleteOuter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Curvature


/-- The price and node certificates cover every larger cut in the outer interval. -/
theorem largerComplete : Bridge.largerChecks :=
  outerLarger First.BlockOuter.result Mid.Generated.outerNodes

theorem remainingSmall (h : Bridge.smallChecks) {p : ℝ}
    (l : 53/100 ≤ p) (u : p ≤ 107/200) : Quantum.ProjectiveOneBit p :=
  Bridge.projective_of_sizes h largerComplete l u

end Chart.Curvature
end
end N18.Interpolation.LabelLaw.Ball
