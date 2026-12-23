import N18.Radial.ChartAdaptiveAllMidZero
import N18.Radial.ChartAdaptiveAllMidOne
import N18.Radial.ChartAdaptiveAllMidTwo
import N18.Radial.ChartAdaptiveAllMidThree
import N18.Radial.ChartAdaptiveAllMidFour
import N18.Radial.ChartAdaptiveAllMidFive
import N18.Radial.ChartAdaptiveAllMidSix
import N18.Radial.ChartAdaptiveAllMidSeven
import N18.Radial.ChartAdaptiveAllMidEight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive
open Batch Chart.Series

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem innerMidComplete :
    ∀ B ∈ innerMid.leaves, Done innerEngine 85000 150000 true B := by
  intro B h
  change B ∈ [innerMid_0, innerMid_1, innerMid_2, innerMid_3, innerMid_4, innerMid_5, innerMid_6, innerMid_7, innerMid_8] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact AllMidZero.complete
  · exact AllMidOne.complete
  · exact AllMidTwo.complete
  · exact AllMidThree.complete
  · exact AllMidFour.complete
  · exact AllMidFive.complete
  · exact AllMidSix.complete
  · exact AllMidSeven.complete
  · exact AllMidEight.complete

end Chart.Adaptive
end
end N18.Interpolation.LabelLaw.Ball
