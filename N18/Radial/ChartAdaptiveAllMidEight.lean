import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerMid8C24000T0S6760
import N18.Radial.ChartDataInnerMid8C25565T0S6760
import N18.Radial.ChartDataInnerMid8C27130T0S6760
import N18.Radial.ChartDataInnerMid8C28695T0S6760
import N18.Radial.ChartDataInnerMid8C30260T0S6760
import N18.Radial.ChartDataInnerMid8C31826T0S6760
import N18.Radial.ChartDataInnerMid8C33391T0S6760
import N18.Radial.ChartDataInnerMid8C34956T0S6760
import N18.Radial.ChartDataInnerMid8C36521T0S6760
import N18.Radial.ChartDataInnerMid8C38086T0S6760
import N18.Radial.ChartDataInnerMid8C39652T0S6760
import N18.Radial.ChartDataInnerMid8C41217T0S6760
import N18.Radial.ChartDataInnerMid8C42782T0S6760
import N18.Radial.ChartDataInnerMid8C44347T0S6760
import N18.Radial.ChartDataInnerMid8C45913T0S6760
import N18.Radial.ChartDataInnerMid8C47478T0S6760
import N18.Radial.ChartDataInnerMid8C49043T0S6760
import N18.Radial.ChartDataInnerMid8C50608T0S6760
import N18.Radial.ChartDataInnerMid8C52173T0S6760
import N18.Radial.ChartDataInnerMid8C53739T0S6760
import N18.Radial.ChartDataInnerMid8C55304T0S6760
import N18.Radial.ChartDataInnerMid8C56869T0S6760
import N18.Radial.ChartDataInnerMid8C58434T0S6760
import N18.Radial.ChartDataInnerMid8C60000T0S6760

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllMidEight
open Batch Chart.Series

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨6760,[24000,25565,27130,28695,30260,31826,33391,34956,36521,38086,39652,41217,42782,44347,45913,47478,49043,50608,52173,53739,55304,56869,58434,60000],((innerMid_8.t₀ :: innerMid_8.ts).drop 0).take 13⟩

theorem priced0 : Priced innerEngine 85000 150000 true innerMid_8 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerMid8C24000T0S6760.result
  · exact Fast.BlockInnerMid8C25565T0S6760.result
  · exact Fast.BlockInnerMid8C27130T0S6760.result
  · exact Fast.BlockInnerMid8C28695T0S6760.result
  · exact Fast.BlockInnerMid8C30260T0S6760.result
  · exact Fast.BlockInnerMid8C31826T0S6760.result
  · exact Fast.BlockInnerMid8C33391T0S6760.result
  · exact Fast.BlockInnerMid8C34956T0S6760.result
  · exact Fast.BlockInnerMid8C36521T0S6760.result
  · exact Fast.BlockInnerMid8C38086T0S6760.result
  · exact Fast.BlockInnerMid8C39652T0S6760.result
  · exact Fast.BlockInnerMid8C41217T0S6760.result
  · exact Fast.BlockInnerMid8C42782T0S6760.result
  · exact Fast.BlockInnerMid8C44347T0S6760.result
  · exact Fast.BlockInnerMid8C45913T0S6760.result
  · exact Fast.BlockInnerMid8C47478T0S6760.result
  · exact Fast.BlockInnerMid8C49043T0S6760.result
  · exact Fast.BlockInnerMid8C50608T0S6760.result
  · exact Fast.BlockInnerMid8C52173T0S6760.result
  · exact Fast.BlockInnerMid8C53739T0S6760.result
  · exact Fast.BlockInnerMid8C55304T0S6760.result
  · exact Fast.BlockInnerMid8C56869T0S6760.result
  · exact Fast.BlockInnerMid8C58434T0S6760.result
  · exact Fast.BlockInnerMid8C60000T0S6760.result

theorem complete : Done innerEngine 85000 150000 true innerMid_8 := by
  apply common
  exact ⟨by decide +kernel, 6760, by decide, priced0⟩


end Chart.Adaptive.AllMidEight
end
end N18.Interpolation.LabelLaw.Ball
