import N18.Radial.ChartKeys

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section



namespace Chart.Bank
open N18.Interpolation.LabelLaw.Ball.Offers

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem known_zero : lowPairs.all matchPair = true := by decide +kernel
theorem known_high : highPairs.all matchPair = true := by decide +kernel
theorem known_wide : outerPairs.all matchPair = true := by decide +kernel

theorem node_valid : ∀ i, (catalogue i).node.valid = true := by decide +kernel

end Chart.Bank
end
end N18.Interpolation.LabelLaw.Ball
