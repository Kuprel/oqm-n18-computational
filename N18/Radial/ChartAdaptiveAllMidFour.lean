import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerMid4C0T0S8600
import N18.Radial.ChartDataInnerMid4C2000T0S8600
import N18.Radial.ChartDataInnerMid4C4000T0S8600
import N18.Radial.ChartDataInnerMid4C6000T0S8600
import N18.Radial.ChartDataInnerMid4C8000T0S8600
import N18.Radial.ChartDataInnerMid4C10000T0S8600
import N18.Radial.ChartDataInnerMid4C12000T0S8600
import N18.Radial.ChartDataInnerMid4C14000T0S8600
import N18.Radial.ChartDataInnerMid4C16000T0S8600
import N18.Radial.ChartDataInnerMid4C18000T0S8600
import N18.Radial.ChartDataInnerMid4C20000T0S8600
import N18.Radial.ChartDataInnerMid4C22000T0S8600
import N18.Radial.ChartDataInnerMid4C24000T0S8600
import N18.Radial.ChartDataInnerMid4C26000T0S8600
import N18.Radial.ChartDataInnerMid4C28000T0S8600
import N18.Radial.ChartDataInnerMid4C30000T0S8600

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllMidFour
open Batch Chart.Series

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨8600,[0,2000,4000,6000,8000,10000,12000,14000,16000,18000,20000,22000,24000,26000,28000,30000],((innerMid_4.t₀ :: innerMid_4.ts).drop 0).take 20⟩

theorem priced0 : Priced innerEngine 85000 150000 true innerMid_4 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerMid4C0T0S8600.result
  · exact Fast.BlockInnerMid4C2000T0S8600.result
  · exact Fast.BlockInnerMid4C4000T0S8600.result
  · exact Fast.BlockInnerMid4C6000T0S8600.result
  · exact Fast.BlockInnerMid4C8000T0S8600.result
  · exact Fast.BlockInnerMid4C10000T0S8600.result
  · exact Fast.BlockInnerMid4C12000T0S8600.result
  · exact Fast.BlockInnerMid4C14000T0S8600.result
  · exact Fast.BlockInnerMid4C16000T0S8600.result
  · exact Fast.BlockInnerMid4C18000T0S8600.result
  · exact Fast.BlockInnerMid4C20000T0S8600.result
  · exact Fast.BlockInnerMid4C22000T0S8600.result
  · exact Fast.BlockInnerMid4C24000T0S8600.result
  · exact Fast.BlockInnerMid4C26000T0S8600.result
  · exact Fast.BlockInnerMid4C28000T0S8600.result
  · exact Fast.BlockInnerMid4C30000T0S8600.result

theorem complete : Done innerEngine 85000 150000 true innerMid_4 := by
  apply common
  exact ⟨by decide +kernel, 8600, by decide, priced0⟩


end Chart.Adaptive.AllMidFour
end
end N18.Interpolation.LabelLaw.Ball
