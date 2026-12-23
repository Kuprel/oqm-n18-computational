import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerLow4C0T0S7170
import N18.Radial.ChartDataInnerLow4C0T14S7170
import N18.Radial.ChartDataInnerLow4C1538T0S7170
import N18.Radial.ChartDataInnerLow4C1538T14S7170
import N18.Radial.ChartDataInnerLow4C3076T0S7170
import N18.Radial.ChartDataInnerLow4C3076T14S7170
import N18.Radial.ChartDataInnerLow4C4615T0S7170
import N18.Radial.ChartDataInnerLow4C4615T14S7170
import N18.Radial.ChartDataInnerLow4C6153T0S7170
import N18.Radial.ChartDataInnerLow4C6153T14S7170
import N18.Radial.ChartDataInnerLow4C7692T0S7170
import N18.Radial.ChartDataInnerLow4C7692T14S7170
import N18.Radial.ChartDataInnerLow4C9230T0S7170
import N18.Radial.ChartDataInnerLow4C9230T14S7170
import N18.Radial.ChartDataInnerLow4C10769T0S7170
import N18.Radial.ChartDataInnerLow4C10769T14S7170
import N18.Radial.ChartDataInnerLow4C12307T0S7170
import N18.Radial.ChartDataInnerLow4C12307T14S7170
import N18.Radial.ChartDataInnerLow4C13846T0S7170
import N18.Radial.ChartDataInnerLow4C13846T14S7170
import N18.Radial.ChartDataInnerLow4C15384T0S7170
import N18.Radial.ChartDataInnerLow4C15384T14S7170
import N18.Radial.ChartDataInnerLow4C16923T0S7170
import N18.Radial.ChartDataInnerLow4C16923T14S7170
import N18.Radial.ChartDataInnerLow4C18461T0S7170
import N18.Radial.ChartDataInnerLow4C18461T14S7170
import N18.Radial.ChartDataInnerLow4C20000T0S7170
import N18.Radial.ChartDataInnerLow4C20000T14S7170

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllLowFour
open Batch Chart.Series

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨7170,[0,1538,3076,4615,6153,7692,9230,10769,12307,13846,15384,16923,18461,20000],((innerLow_4.t₀ :: innerLow_4.ts).drop 0).take 27⟩

theorem priced0 : Priced innerEngine 45000 85000 true innerLow_4 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C0T0S7170.result Fast.BlockInnerLow4C0T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C1538T0S7170.result Fast.BlockInnerLow4C1538T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C3076T0S7170.result Fast.BlockInnerLow4C3076T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C4615T0S7170.result Fast.BlockInnerLow4C4615T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C6153T0S7170.result Fast.BlockInnerLow4C6153T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C7692T0S7170.result Fast.BlockInnerLow4C7692T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C9230T0S7170.result Fast.BlockInnerLow4C9230T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C10769T0S7170.result Fast.BlockInnerLow4C10769T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C12307T0S7170.result Fast.BlockInnerLow4C12307T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C13846T0S7170.result Fast.BlockInnerLow4C13846T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C15384T0S7170.result Fast.BlockInnerLow4C15384T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C16923T0S7170.result Fast.BlockInnerLow4C16923T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C18461T0S7170.result Fast.BlockInnerLow4C18461T14S7170.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLow4C20000T0S7170.result Fast.BlockInnerLow4C20000T14S7170.result)

theorem complete : Done innerEngine 45000 85000 true innerLow_4 := by
  apply common
  exact ⟨by decide +kernel, 7170, by decide, priced0⟩


end Chart.Adaptive.AllLowFour
end
end N18.Interpolation.LabelLaw.Ball
