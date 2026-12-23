import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerMid6C0T0S7050
import N18.Radial.ChartDataInnerMid6C1578T0S7050
import N18.Radial.ChartDataInnerMid6C1578T0S7520
import N18.Radial.ChartDataInnerMid6C3157T0S7520
import N18.Radial.ChartDataInnerMid6C4736T0S7520
import N18.Radial.ChartDataInnerMid6C6315T0S7520
import N18.Radial.ChartDataInnerMid6C7894T0S7520
import N18.Radial.ChartDataInnerMid6C9473T0S7520
import N18.Radial.ChartDataInnerMid6C11052T0S7520
import N18.Radial.ChartDataInnerMid6C12631T0S7520
import N18.Radial.ChartDataInnerMid6C14210T0S7520
import N18.Radial.ChartDataInnerMid6C15789T0S7520
import N18.Radial.ChartDataInnerMid6C17368T0S7520
import N18.Radial.ChartDataInnerMid6C18947T0S7520
import N18.Radial.ChartDataInnerMid6C20526T0S7520
import N18.Radial.ChartDataInnerMid6C22105T0S7520
import N18.Radial.ChartDataInnerMid6C23684T0S7520
import N18.Radial.ChartDataInnerMid6C25263T0S7520
import N18.Radial.ChartDataInnerMid6C26842T0S7520
import N18.Radial.ChartDataInnerMid6C28421T0S7520
import N18.Radial.ChartDataInnerMid6C30000T0S7520
import N18.Radial.ChartDataInnerMid6C31578T0S7520
import N18.Radial.ChartDataInnerMid6C33157T0S7520
import N18.Radial.ChartDataInnerMid6C34736T0S7520
import N18.Radial.ChartDataInnerMid6C36315T0S7520
import N18.Radial.ChartDataInnerMid6C37894T0S7520
import N18.Radial.ChartDataInnerMid6C39473T0S7520
import N18.Radial.ChartDataInnerMid6C41052T0S7520
import N18.Radial.ChartDataInnerMid6C42631T0S7520
import N18.Radial.ChartDataInnerMid6C44210T0S7520
import N18.Radial.ChartDataInnerMid6C45789T0S7520
import N18.Radial.ChartDataInnerMid6C47368T0S7520
import N18.Radial.ChartDataInnerMid6C48947T0S7520
import N18.Radial.ChartDataInnerMid6C50526T0S7520
import N18.Radial.ChartDataInnerMid6C52105T0S7520
import N18.Radial.ChartDataInnerMid6C53684T0S7520
import N18.Radial.ChartDataInnerMid6C55263T0S7520
import N18.Radial.ChartDataInnerMid6C56842T0S7520
import N18.Radial.ChartDataInnerMid6C58421T0S7520
import N18.Radial.ChartDataInnerMid6C60000T0S7520

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllMidSix
open Batch Chart.Series

set_option maxHeartbeats 25000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨7050,[0,1578],((innerMid_6.t₀ :: innerMid_6.ts).drop 0).take 12⟩

theorem priced0 : Priced innerEngine 85000 150000 true innerMid_6 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact Fast.BlockInnerMid6C0T0S7050.result
  · exact Fast.BlockInnerMid6C1578T0S7050.result

def piece1 : Patch := ⟨7520,[1578,3157,4736,6315,7894,9473,11052,12631,14210,15789,17368,18947,20526,22105,23684,25263,26842,28421,30000,31578,33157,34736,36315,37894,39473,41052,42631,44210,45789,47368,48947,50526,52105,53684,55263,56842,58421,60000],((innerMid_6.t₀ :: innerMid_6.ts).drop 0).take 12⟩

theorem priced1 : Priced innerEngine 85000 150000 true innerMid_6 piece1 := by
  intro c hc
  simp only [piece1,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerMid6C1578T0S7520.result
  · exact Fast.BlockInnerMid6C3157T0S7520.result
  · exact Fast.BlockInnerMid6C4736T0S7520.result
  · exact Fast.BlockInnerMid6C6315T0S7520.result
  · exact Fast.BlockInnerMid6C7894T0S7520.result
  · exact Fast.BlockInnerMid6C9473T0S7520.result
  · exact Fast.BlockInnerMid6C11052T0S7520.result
  · exact Fast.BlockInnerMid6C12631T0S7520.result
  · exact Fast.BlockInnerMid6C14210T0S7520.result
  · exact Fast.BlockInnerMid6C15789T0S7520.result
  · exact Fast.BlockInnerMid6C17368T0S7520.result
  · exact Fast.BlockInnerMid6C18947T0S7520.result
  · exact Fast.BlockInnerMid6C20526T0S7520.result
  · exact Fast.BlockInnerMid6C22105T0S7520.result
  · exact Fast.BlockInnerMid6C23684T0S7520.result
  · exact Fast.BlockInnerMid6C25263T0S7520.result
  · exact Fast.BlockInnerMid6C26842T0S7520.result
  · exact Fast.BlockInnerMid6C28421T0S7520.result
  · exact Fast.BlockInnerMid6C30000T0S7520.result
  · exact Fast.BlockInnerMid6C31578T0S7520.result
  · exact Fast.BlockInnerMid6C33157T0S7520.result
  · exact Fast.BlockInnerMid6C34736T0S7520.result
  · exact Fast.BlockInnerMid6C36315T0S7520.result
  · exact Fast.BlockInnerMid6C37894T0S7520.result
  · exact Fast.BlockInnerMid6C39473T0S7520.result
  · exact Fast.BlockInnerMid6C41052T0S7520.result
  · exact Fast.BlockInnerMid6C42631T0S7520.result
  · exact Fast.BlockInnerMid6C44210T0S7520.result
  · exact Fast.BlockInnerMid6C45789T0S7520.result
  · exact Fast.BlockInnerMid6C47368T0S7520.result
  · exact Fast.BlockInnerMid6C48947T0S7520.result
  · exact Fast.BlockInnerMid6C50526T0S7520.result
  · exact Fast.BlockInnerMid6C52105T0S7520.result
  · exact Fast.BlockInnerMid6C53684T0S7520.result
  · exact Fast.BlockInnerMid6C55263T0S7520.result
  · exact Fast.BlockInnerMid6C56842T0S7520.result
  · exact Fast.BlockInnerMid6C58421T0S7520.result
  · exact Fast.BlockInnerMid6C60000T0S7520.result

theorem complete : Done innerEngine 85000 150000 true innerMid_6 := by
  apply combine (ws := [piece0,piece1])
  · decide +kernel
  · decide +kernel
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact priced0
  · exact priced1

end Chart.Adaptive.AllMidSix
end
end N18.Interpolation.LabelLaw.Ball
