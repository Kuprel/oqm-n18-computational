import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerLow5C20000T0S7310
import N18.Radial.ChartDataInnerLow5C20000T12S7310
import N18.Radial.ChartDataInnerLow5C21600T0S7310
import N18.Radial.ChartDataInnerLow5C21600T12S7310
import N18.Radial.ChartDataInnerLow5C23200T0S7310
import N18.Radial.ChartDataInnerLow5C23200T12S7310
import N18.Radial.ChartDataInnerLow5C24800T0S7310
import N18.Radial.ChartDataInnerLow5C24800T12S7310
import N18.Radial.ChartDataInnerLow5C26400T0S7310
import N18.Radial.ChartDataInnerLow5C26400T12S7310
import N18.Radial.ChartDataInnerLow5C28000T0S7310
import N18.Radial.ChartDataInnerLow5C28000T12S7310
import N18.Radial.ChartDataInnerLow5C29600T0S7310
import N18.Radial.ChartDataInnerLow5C29600T12S7310
import N18.Radial.ChartDataInnerLow5C31200T0S7310
import N18.Radial.ChartDataInnerLow5C31200T12S7310
import N18.Radial.ChartDataInnerLow5C32800T0S7310
import N18.Radial.ChartDataInnerLow5C32800T12S7310
import N18.Radial.ChartDataInnerLow5C34400T0S7310
import N18.Radial.ChartDataInnerLow5C34400T12S7310
import N18.Radial.ChartDataInnerLow5C36000T0S7310
import N18.Radial.ChartDataInnerLow5C36000T12S7310
import N18.Radial.ChartDataInnerLow5C37600T0S7310
import N18.Radial.ChartDataInnerLow5C37600T12S7310
import N18.Radial.ChartDataInnerLow5C39200T0S7310
import N18.Radial.ChartDataInnerLow5C39200T12S7310
import N18.Radial.ChartDataInnerLow5C40800T0S7310
import N18.Radial.ChartDataInnerLow5C40800T12S7310
import N18.Radial.ChartDataInnerLow5C42400T0S7310
import N18.Radial.ChartDataInnerLow5C42400T12S7310
import N18.Radial.ChartDataInnerLow5C44000T0S7310
import N18.Radial.ChartDataInnerLow5C44000T12S7310
import N18.Radial.ChartDataInnerLow5C45600T0S7310
import N18.Radial.ChartDataInnerLow5C45600T12S7310
import N18.Radial.ChartDataInnerLow5C47200T0S7310
import N18.Radial.ChartDataInnerLow5C47200T12S7310
import N18.Radial.ChartDataInnerLow5C48800T0S7310
import N18.Radial.ChartDataInnerLow5C48800T12S7310
import N18.Radial.ChartDataInnerLow5C50400T0S7310
import N18.Radial.ChartDataInnerLow5C50400T12S7310
import N18.Radial.ChartDataInnerLow5C52000T0S7310
import N18.Radial.ChartDataInnerLow5C52000T12S7310
import N18.Radial.ChartDataInnerLow5C53600T0S7310
import N18.Radial.ChartDataInnerLow5C53600T12S7310
import N18.Radial.ChartDataInnerLow5C55200T0S7310
import N18.Radial.ChartDataInnerLow5C55200T12S7310
import N18.Radial.ChartDataInnerLow5C56800T0S7310
import N18.Radial.ChartDataInnerLow5C56800T12S7310
import N18.Radial.ChartDataInnerLow5C58400T0S7310
import N18.Radial.ChartDataInnerLow5C58400T12S7310
import N18.Radial.ChartDataInnerLow5C60000T0S7310
import N18.Radial.ChartDataInnerLow5C60000T12S7310

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllLowFive
open Batch Chart.Series

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨7310,[20000,21600,23200,24800,26400,28000,29600,31200,32800,34400,36000,37600,39200,40800,42400,44000,45600,47200,48800,50400,52000,53600,55200,56800,58400,60000],((innerLow_5.t₀ :: innerLow_5.ts).drop 0).take 24⟩

theorem priced0 : Priced innerEngine 45000 85000 true innerLow_5 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C20000T0S7310.result Fast.BlockInnerLow5C20000T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C21600T0S7310.result Fast.BlockInnerLow5C21600T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C23200T0S7310.result Fast.BlockInnerLow5C23200T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C24800T0S7310.result Fast.BlockInnerLow5C24800T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C26400T0S7310.result Fast.BlockInnerLow5C26400T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C28000T0S7310.result Fast.BlockInnerLow5C28000T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C29600T0S7310.result Fast.BlockInnerLow5C29600T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C31200T0S7310.result Fast.BlockInnerLow5C31200T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C32800T0S7310.result Fast.BlockInnerLow5C32800T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C34400T0S7310.result Fast.BlockInnerLow5C34400T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C36000T0S7310.result Fast.BlockInnerLow5C36000T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C37600T0S7310.result Fast.BlockInnerLow5C37600T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C39200T0S7310.result Fast.BlockInnerLow5C39200T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C40800T0S7310.result Fast.BlockInnerLow5C40800T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C42400T0S7310.result Fast.BlockInnerLow5C42400T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C44000T0S7310.result Fast.BlockInnerLow5C44000T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C45600T0S7310.result Fast.BlockInnerLow5C45600T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C47200T0S7310.result Fast.BlockInnerLow5C47200T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C48800T0S7310.result Fast.BlockInnerLow5C48800T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C50400T0S7310.result Fast.BlockInnerLow5C50400T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C52000T0S7310.result Fast.BlockInnerLow5C52000T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C53600T0S7310.result Fast.BlockInnerLow5C53600T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C55200T0S7310.result Fast.BlockInnerLow5C55200T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C56800T0S7310.result Fast.BlockInnerLow5C56800T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C58400T0S7310.result Fast.BlockInnerLow5C58400T12S7310.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow5C60000T0S7310.result Fast.BlockInnerLow5C60000T12S7310.result)

theorem complete : Done innerEngine 45000 85000 true innerLow_5 := by
  apply common
  exact ⟨by decide +kernel, 7310, by decide, priced0⟩


end Chart.Adaptive.AllLowFive
end
end N18.Interpolation.LabelLaw.Ball
