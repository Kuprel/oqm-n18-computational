import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerLow2C0T0S7550
import N18.Radial.ChartDataInnerLow2C0T20S7550
import N18.Radial.ChartDataInnerLow2C0T40S7550
import N18.Radial.ChartDataInnerLow2C0T60S7550
import N18.Radial.ChartDataInnerLow2C0T80S7550
import N18.Radial.ChartDataInnerLow2C0T100S7550
import N18.Radial.ChartDataInnerLow2C1666T0S7550
import N18.Radial.ChartDataInnerLow2C1666T20S7550
import N18.Radial.ChartDataInnerLow2C1666T40S7550
import N18.Radial.ChartDataInnerLow2C1666T60S7550
import N18.Radial.ChartDataInnerLow2C1666T80S7550
import N18.Radial.ChartDataInnerLow2C1666T100S7550
import N18.Radial.ChartDataInnerLow2C3333T0S7550
import N18.Radial.ChartDataInnerLow2C3333T20S7550
import N18.Radial.ChartDataInnerLow2C3333T40S7550
import N18.Radial.ChartDataInnerLow2C3333T60S7550
import N18.Radial.ChartDataInnerLow2C3333T80S7550
import N18.Radial.ChartDataInnerLow2C3333T100S7550
import N18.Radial.ChartDataInnerLow2C5000T0S7550
import N18.Radial.ChartDataInnerLow2C5000T20S7550
import N18.Radial.ChartDataInnerLow2C5000T40S7550
import N18.Radial.ChartDataInnerLow2C5000T60S7550
import N18.Radial.ChartDataInnerLow2C5000T80S7550
import N18.Radial.ChartDataInnerLow2C5000T100S7550
import N18.Radial.ChartDataInnerLow2C6666T0S7550
import N18.Radial.ChartDataInnerLow2C6666T20S7550
import N18.Radial.ChartDataInnerLow2C6666T40S7550
import N18.Radial.ChartDataInnerLow2C6666T60S7550
import N18.Radial.ChartDataInnerLow2C6666T80S7550
import N18.Radial.ChartDataInnerLow2C6666T100S7550
import N18.Radial.ChartDataInnerLow2C8333T0S7550
import N18.Radial.ChartDataInnerLow2C8333T20S7550
import N18.Radial.ChartDataInnerLow2C8333T40S7550
import N18.Radial.ChartDataInnerLow2C8333T60S7550
import N18.Radial.ChartDataInnerLow2C8333T80S7550
import N18.Radial.ChartDataInnerLow2C8333T100S7550
import N18.Radial.ChartDataInnerLow2C10000T0S7550
import N18.Radial.ChartDataInnerLow2C10000T20S7550
import N18.Radial.ChartDataInnerLow2C10000T40S7550
import N18.Radial.ChartDataInnerLow2C10000T60S7550
import N18.Radial.ChartDataInnerLow2C10000T80S7550
import N18.Radial.ChartDataInnerLow2C10000T100S7550
import N18.Radial.ChartDataInnerLow2C11666T0S7550
import N18.Radial.ChartDataInnerLow2C11666T20S7550
import N18.Radial.ChartDataInnerLow2C11666T40S7550
import N18.Radial.ChartDataInnerLow2C11666T60S7550
import N18.Radial.ChartDataInnerLow2C11666T80S7550
import N18.Radial.ChartDataInnerLow2C11666T100S7550
import N18.Radial.ChartDataInnerLow2C13333T0S7550
import N18.Radial.ChartDataInnerLow2C13333T20S7550
import N18.Radial.ChartDataInnerLow2C13333T40S7550
import N18.Radial.ChartDataInnerLow2C13333T60S7550
import N18.Radial.ChartDataInnerLow2C13333T80S7550
import N18.Radial.ChartDataInnerLow2C13333T100S7550
import N18.Radial.ChartDataInnerLow2C15000T0S7550
import N18.Radial.ChartDataInnerLow2C15000T20S7550
import N18.Radial.ChartDataInnerLow2C15000T40S7550
import N18.Radial.ChartDataInnerLow2C15000T60S7550
import N18.Radial.ChartDataInnerLow2C15000T80S7550
import N18.Radial.ChartDataInnerLow2C15000T100S7550
import N18.Radial.ChartDataInnerLow2C16666T0S7550
import N18.Radial.ChartDataInnerLow2C16666T20S7550
import N18.Radial.ChartDataInnerLow2C16666T40S7550
import N18.Radial.ChartDataInnerLow2C16666T60S7550
import N18.Radial.ChartDataInnerLow2C16666T80S7550
import N18.Radial.ChartDataInnerLow2C16666T100S7550
import N18.Radial.ChartDataInnerLow2C18333T0S7550
import N18.Radial.ChartDataInnerLow2C18333T20S7550
import N18.Radial.ChartDataInnerLow2C18333T40S7550
import N18.Radial.ChartDataInnerLow2C18333T60S7550
import N18.Radial.ChartDataInnerLow2C18333T80S7550
import N18.Radial.ChartDataInnerLow2C18333T100S7550
import N18.Radial.ChartDataInnerLow2C20000T0S7550
import N18.Radial.ChartDataInnerLow2C20000T20S7550
import N18.Radial.ChartDataInnerLow2C20000T40S7550
import N18.Radial.ChartDataInnerLow2C20000T60S7550
import N18.Radial.ChartDataInnerLow2C20000T80S7550
import N18.Radial.ChartDataInnerLow2C20000T100S7550

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllLowTwo
open Batch Chart.Series

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨7550,[0,1666,3333,5000,6666,8333,10000,11666,13333,15000,16666,18333,20000],((innerLow_2.t₀ :: innerLow_2.ts).drop 0).take 115⟩

theorem priced0 : Priced innerEngine 45000 85000 true innerLow_2 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C0T0S7550.result Fast.BlockInnerLow2C0T20S7550.result) Fast.BlockInnerLow2C0T40S7550.result) Fast.BlockInnerLow2C0T60S7550.result) Fast.BlockInnerLow2C0T80S7550.result) Fast.BlockInnerLow2C0T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C1666T0S7550.result Fast.BlockInnerLow2C1666T20S7550.result) Fast.BlockInnerLow2C1666T40S7550.result) Fast.BlockInnerLow2C1666T60S7550.result) Fast.BlockInnerLow2C1666T80S7550.result) Fast.BlockInnerLow2C1666T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C3333T0S7550.result Fast.BlockInnerLow2C3333T20S7550.result) Fast.BlockInnerLow2C3333T40S7550.result) Fast.BlockInnerLow2C3333T60S7550.result) Fast.BlockInnerLow2C3333T80S7550.result) Fast.BlockInnerLow2C3333T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C5000T0S7550.result Fast.BlockInnerLow2C5000T20S7550.result) Fast.BlockInnerLow2C5000T40S7550.result) Fast.BlockInnerLow2C5000T60S7550.result) Fast.BlockInnerLow2C5000T80S7550.result) Fast.BlockInnerLow2C5000T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C6666T0S7550.result Fast.BlockInnerLow2C6666T20S7550.result) Fast.BlockInnerLow2C6666T40S7550.result) Fast.BlockInnerLow2C6666T60S7550.result) Fast.BlockInnerLow2C6666T80S7550.result) Fast.BlockInnerLow2C6666T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C8333T0S7550.result Fast.BlockInnerLow2C8333T20S7550.result) Fast.BlockInnerLow2C8333T40S7550.result) Fast.BlockInnerLow2C8333T60S7550.result) Fast.BlockInnerLow2C8333T80S7550.result) Fast.BlockInnerLow2C8333T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C10000T0S7550.result Fast.BlockInnerLow2C10000T20S7550.result) Fast.BlockInnerLow2C10000T40S7550.result) Fast.BlockInnerLow2C10000T60S7550.result) Fast.BlockInnerLow2C10000T80S7550.result) Fast.BlockInnerLow2C10000T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C11666T0S7550.result Fast.BlockInnerLow2C11666T20S7550.result) Fast.BlockInnerLow2C11666T40S7550.result) Fast.BlockInnerLow2C11666T60S7550.result) Fast.BlockInnerLow2C11666T80S7550.result) Fast.BlockInnerLow2C11666T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C13333T0S7550.result Fast.BlockInnerLow2C13333T20S7550.result) Fast.BlockInnerLow2C13333T40S7550.result) Fast.BlockInnerLow2C13333T60S7550.result) Fast.BlockInnerLow2C13333T80S7550.result) Fast.BlockInnerLow2C13333T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C15000T0S7550.result Fast.BlockInnerLow2C15000T20S7550.result) Fast.BlockInnerLow2C15000T40S7550.result) Fast.BlockInnerLow2C15000T60S7550.result) Fast.BlockInnerLow2C15000T80S7550.result) Fast.BlockInnerLow2C15000T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C16666T0S7550.result Fast.BlockInnerLow2C16666T20S7550.result) Fast.BlockInnerLow2C16666T40S7550.result) Fast.BlockInnerLow2C16666T60S7550.result) Fast.BlockInnerLow2C16666T80S7550.result) Fast.BlockInnerLow2C16666T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C18333T0S7550.result Fast.BlockInnerLow2C18333T20S7550.result) Fast.BlockInnerLow2C18333T40S7550.result) Fast.BlockInnerLow2C18333T60S7550.result) Fast.BlockInnerLow2C18333T80S7550.result) Fast.BlockInnerLow2C18333T100S7550.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow2C20000T0S7550.result Fast.BlockInnerLow2C20000T20S7550.result) Fast.BlockInnerLow2C20000T40S7550.result) Fast.BlockInnerLow2C20000T60S7550.result) Fast.BlockInnerLow2C20000T80S7550.result) Fast.BlockInnerLow2C20000T100S7550.result)

theorem complete : Done innerEngine 45000 85000 true innerLow_2 := by
  apply common
  exact ⟨by decide +kernel, 7550, by decide, priced0⟩


end Chart.Adaptive.AllLowTwo
end
end N18.Interpolation.LabelLaw.Ball
