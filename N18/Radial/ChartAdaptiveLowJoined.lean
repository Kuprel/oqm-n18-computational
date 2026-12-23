import N18.Radial.ChartAdaptiveAllLowZero
import N18.Radial.ChartAdaptiveAllLowOne
import N18.Radial.ChartAdaptiveAllLowTwo
import N18.Radial.ChartAdaptiveAllLowThree
import N18.Radial.ChartAdaptiveAllLowFour
import N18.Radial.ChartAdaptiveAllLowFive
import N18.Radial.ChartAdaptiveAllLowSix
import N18.Radial.ChartAdaptiveAllLowSeven
import N18.Radial.ChartAdaptiveAllLowEight

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive
open Batch Chart.Series

set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

theorem innerLowComplete :
    ∀ B ∈ innerLow.leaves, Done innerEngine 45000 85000 true B := by
  intro B h
  change B ∈ [innerLow_0, innerLow_1, innerLow_2, innerLow_3, innerLow_4, innerLow_5, innerLow_6, innerLow_7, innerLow_8] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact AllLowZero.complete
  · exact AllLowOne.complete
  · exact AllLowTwo.complete
  · exact AllLowThree.complete
  · exact AllLowFour.complete
  · exact AllLowFive.complete
  · exact AllLowSix.complete
  · exact AllLowSeven.complete
  · exact AllLowEight.complete

end Chart.Adaptive
end
end N18.Interpolation.LabelLaw.Ball
