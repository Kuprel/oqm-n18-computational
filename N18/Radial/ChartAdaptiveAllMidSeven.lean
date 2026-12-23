import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerMid7C0T0S5180
import N18.Radial.ChartDataInnerMid7C1090T0S5180
import N18.Radial.ChartDataInnerMid7C2181T0S5180
import N18.Radial.ChartDataInnerMid7C3272T0S5180
import N18.Radial.ChartDataInnerMid7C4363T0S5180
import N18.Radial.ChartDataInnerMid7C5454T0S5180
import N18.Radial.ChartDataInnerMid7C6545T0S5180
import N18.Radial.ChartDataInnerMid7C7636T0S5180
import N18.Radial.ChartDataInnerMid7C8727T0S5180
import N18.Radial.ChartDataInnerMid7C9818T0S5180
import N18.Radial.ChartDataInnerMid7C10909T0S5180
import N18.Radial.ChartDataInnerMid7C12000T0S5180
import N18.Radial.ChartDataInnerMid7C13090T0S5180
import N18.Radial.ChartDataInnerMid7C14181T0S5180
import N18.Radial.ChartDataInnerMid7C15272T0S5180
import N18.Radial.ChartDataInnerMid7C16363T0S5180
import N18.Radial.ChartDataInnerMid7C17454T0S5180
import N18.Radial.ChartDataInnerMid7C18545T0S5180
import N18.Radial.ChartDataInnerMid7C19636T0S5180
import N18.Radial.ChartDataInnerMid7C20727T0S5180
import N18.Radial.ChartDataInnerMid7C21818T0S5180
import N18.Radial.ChartDataInnerMid7C22909T0S5180
import N18.Radial.ChartDataInnerMid7C24000T0S5180

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllMidSeven
open Batch Chart.Series

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨5180,[0,1090,2181,3272,4363,5454,6545,7636,8727,9818,10909,12000,13090,14181,15272,16363,17454,18545,19636,20727,21818,22909,24000],((innerMid_7.t₀ :: innerMid_7.ts).drop 0).take 16⟩

theorem priced0 : Priced innerEngine 85000 150000 true innerMid_7 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerMid7C0T0S5180.result
  · exact Fast.BlockInnerMid7C1090T0S5180.result
  · exact Fast.BlockInnerMid7C2181T0S5180.result
  · exact Fast.BlockInnerMid7C3272T0S5180.result
  · exact Fast.BlockInnerMid7C4363T0S5180.result
  · exact Fast.BlockInnerMid7C5454T0S5180.result
  · exact Fast.BlockInnerMid7C6545T0S5180.result
  · exact Fast.BlockInnerMid7C7636T0S5180.result
  · exact Fast.BlockInnerMid7C8727T0S5180.result
  · exact Fast.BlockInnerMid7C9818T0S5180.result
  · exact Fast.BlockInnerMid7C10909T0S5180.result
  · exact Fast.BlockInnerMid7C12000T0S5180.result
  · exact Fast.BlockInnerMid7C13090T0S5180.result
  · exact Fast.BlockInnerMid7C14181T0S5180.result
  · exact Fast.BlockInnerMid7C15272T0S5180.result
  · exact Fast.BlockInnerMid7C16363T0S5180.result
  · exact Fast.BlockInnerMid7C17454T0S5180.result
  · exact Fast.BlockInnerMid7C18545T0S5180.result
  · exact Fast.BlockInnerMid7C19636T0S5180.result
  · exact Fast.BlockInnerMid7C20727T0S5180.result
  · exact Fast.BlockInnerMid7C21818T0S5180.result
  · exact Fast.BlockInnerMid7C22909T0S5180.result
  · exact Fast.BlockInnerMid7C24000T0S5180.result

theorem complete : Done innerEngine 85000 150000 true innerMid_7 := by
  apply common
  exact ⟨by decide +kernel, 5180, by decide, priced0⟩


end Chart.Adaptive.AllMidSeven
end
end N18.Interpolation.LabelLaw.Ball
