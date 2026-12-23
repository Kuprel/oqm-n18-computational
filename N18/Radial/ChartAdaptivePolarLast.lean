import N18.Radial.ChartAdaptiveResult
import N18.Radial.ChartDataInnerLast3C0T0S16770
import N18.Radial.ChartDataInnerLast3C3333T0S16770
import N18.Radial.ChartDataInnerLast3C6666T0S16770
import N18.Radial.ChartDataInnerLast3C10000T0S16770
import N18.Radial.ChartDataInnerLast3C13333T0S16770
import N18.Radial.ChartDataInnerLast3C13333T0S22570
import N18.Radial.ChartDataInnerLast3C16666T0S22570
import N18.Radial.ChartDataInnerLast3C20000T0S22570
import N18.Radial.ChartDataInnerLast3C23333T0S22570
import N18.Radial.ChartDataInnerLast3C26666T0S22570
import N18.Radial.ChartDataInnerLast3C30000T0S22570
import N18.Radial.ChartDataInnerLast3C33333T0S22570
import N18.Radial.ChartDataInnerLast3C36666T0S22570
import N18.Radial.ChartDataInnerLast3C40000T0S22570
import N18.Radial.ChartDataInnerLast3C43333T0S22570
import N18.Radial.ChartDataInnerLast3C46666T0S22570
import N18.Radial.ChartDataInnerLast3C50000T0S22570
import N18.Radial.ChartDataInnerLast3C53333T0S22570
import N18.Radial.ChartDataInnerLast3C56666T0S22570
import N18.Radial.ChartDataInnerLast3C60000T0S22570
import N18.Radial.ChartDataInnerLast3C60000T4S22570

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.PolarLast
open Batch Chart.Series

set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨16770,[0,3333,6666,10000,13333],((innerLast_3.t₀ :: innerLast_3.ts).drop 0).take 21⟩

theorem priced0 : Priced innerEngine 0 100000 false innerLast_3 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLast3C0T0S16770.result
  · exact Fast.BlockInnerLast3C3333T0S16770.result
  · exact Fast.BlockInnerLast3C6666T0S16770.result
  · exact Fast.BlockInnerLast3C10000T0S16770.result
  · exact Fast.BlockInnerLast3C13333T0S16770.result

def piece1 : Patch := ⟨22570,[13333,16666,20000,23333,26666,30000,33333,36666,40000,43333,46666,50000,53333,56666,60000],((innerLast_3.t₀ :: innerLast_3.ts).drop 0).take 21⟩

theorem priced1 : Priced innerEngine 0 100000 false innerLast_3 piece1 := by
  intro c hc
  simp only [piece1,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLast3C13333T0S22570.result
  · exact Fast.BlockInnerLast3C16666T0S22570.result
  · exact Fast.BlockInnerLast3C20000T0S22570.result
  · exact Fast.BlockInnerLast3C23333T0S22570.result
  · exact Fast.BlockInnerLast3C26666T0S22570.result
  · exact Fast.BlockInnerLast3C30000T0S22570.result
  · exact Fast.BlockInnerLast3C33333T0S22570.result
  · exact Fast.BlockInnerLast3C36666T0S22570.result
  · exact Fast.BlockInnerLast3C40000T0S22570.result
  · exact Fast.BlockInnerLast3C43333T0S22570.result
  · exact Fast.BlockInnerLast3C46666T0S22570.result
  · exact Fast.BlockInnerLast3C50000T0S22570.result
  · exact Fast.BlockInnerLast3C53333T0S22570.result
  · exact Fast.BlockInnerLast3C56666T0S22570.result
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast3C60000T0S22570.result Fast.BlockInnerLast3C60000T4S22570.result)

theorem complete : Done innerEngine 0 100000 false innerLast_3 := by
  apply combine (ws := [piece0,piece1])
  · decide +kernel
  · decide +kernel
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl
  · exact priced0
  · exact priced1

end Chart.Adaptive.PolarLast
end
end N18.Interpolation.LabelLaw.Ball
