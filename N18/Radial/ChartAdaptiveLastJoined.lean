import N18.Radial.ChartAdaptiveResult
import N18.Radial.ChartAdaptivePolarLast
import N18.Radial.ChartAdaptiveLevelLast
import N18.Radial.ChartAdaptiveArcLast
import N18.Radial.ChartAdaptivePeakLast

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive
open Batch Chart.Series


set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem innerLastComplete :
    ∀ B ∈ innerLast.leaves, Done innerEngine 0 100000 false B := by
  intro B h
  change B ∈ [innerLast_0, innerLast_1, innerLast_2, innerLast_3] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl
  · exact LevelLast.complete
  · exact ArcLast.complete
  · exact PeakLast.complete
  · exact PolarLast.complete

end Chart.Adaptive
end
end N18.Interpolation.LabelLaw.Ball
