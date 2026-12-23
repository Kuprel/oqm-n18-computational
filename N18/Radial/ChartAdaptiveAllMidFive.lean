import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerMid5C30000T0S8275
import N18.Radial.ChartDataInnerMid5C32000T0S8275
import N18.Radial.ChartDataInnerMid5C34000T0S8275
import N18.Radial.ChartDataInnerMid5C36000T0S8275
import N18.Radial.ChartDataInnerMid5C38000T0S8275
import N18.Radial.ChartDataInnerMid5C40000T0S8275
import N18.Radial.ChartDataInnerMid5C42000T0S8275
import N18.Radial.ChartDataInnerMid5C44000T0S8275
import N18.Radial.ChartDataInnerMid5C46000T0S8275
import N18.Radial.ChartDataInnerMid5C48000T0S8275
import N18.Radial.ChartDataInnerMid5C50000T0S8275
import N18.Radial.ChartDataInnerMid5C52000T0S8275
import N18.Radial.ChartDataInnerMid5C54000T0S8275
import N18.Radial.ChartDataInnerMid5C56000T0S8275
import N18.Radial.ChartDataInnerMid5C58000T0S8275
import N18.Radial.ChartDataInnerMid5C60000T0S8275

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllMidFive
open Batch Chart.Series

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨8275,[30000,32000,34000,36000,38000,40000,42000,44000,46000,48000,50000,52000,54000,56000,58000,60000],((innerMid_5.t₀ :: innerMid_5.ts).drop 0).take 22⟩

theorem priced0 : Priced innerEngine 85000 150000 true innerMid_5 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerMid5C30000T0S8275.result
  · exact Fast.BlockInnerMid5C32000T0S8275.result
  · exact Fast.BlockInnerMid5C34000T0S8275.result
  · exact Fast.BlockInnerMid5C36000T0S8275.result
  · exact Fast.BlockInnerMid5C38000T0S8275.result
  · exact Fast.BlockInnerMid5C40000T0S8275.result
  · exact Fast.BlockInnerMid5C42000T0S8275.result
  · exact Fast.BlockInnerMid5C44000T0S8275.result
  · exact Fast.BlockInnerMid5C46000T0S8275.result
  · exact Fast.BlockInnerMid5C48000T0S8275.result
  · exact Fast.BlockInnerMid5C50000T0S8275.result
  · exact Fast.BlockInnerMid5C52000T0S8275.result
  · exact Fast.BlockInnerMid5C54000T0S8275.result
  · exact Fast.BlockInnerMid5C56000T0S8275.result
  · exact Fast.BlockInnerMid5C58000T0S8275.result
  · exact Fast.BlockInnerMid5C60000T0S8275.result

theorem complete : Done innerEngine 85000 150000 true innerMid_5 := by
  apply common
  exact ⟨by decide +kernel, 8275, by decide, priced0⟩


end Chart.Adaptive.AllMidFive
end
end N18.Interpolation.LabelLaw.Ball
