import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerMid3C30000T0S9735
import N18.Radial.ChartDataInnerMid3C30000T22S9735
import N18.Radial.ChartDataInnerMid3C30000T44S9735
import N18.Radial.ChartDataInnerMid3C30000T66S9735
import N18.Radial.ChartDataInnerMid3C32142T0S9735
import N18.Radial.ChartDataInnerMid3C32142T22S9735
import N18.Radial.ChartDataInnerMid3C32142T44S9735
import N18.Radial.ChartDataInnerMid3C32142T66S9735
import N18.Radial.ChartDataInnerMid3C34285T0S9735
import N18.Radial.ChartDataInnerMid3C34285T22S9735
import N18.Radial.ChartDataInnerMid3C34285T44S9735
import N18.Radial.ChartDataInnerMid3C34285T66S9735
import N18.Radial.ChartDataInnerMid3C36428T0S9735
import N18.Radial.ChartDataInnerMid3C36428T22S9735
import N18.Radial.ChartDataInnerMid3C36428T44S9735
import N18.Radial.ChartDataInnerMid3C36428T66S9735
import N18.Radial.ChartDataInnerMid3C38571T0S9735
import N18.Radial.ChartDataInnerMid3C38571T22S9735
import N18.Radial.ChartDataInnerMid3C38571T44S9735
import N18.Radial.ChartDataInnerMid3C38571T66S9735
import N18.Radial.ChartDataInnerMid3C40714T0S9735
import N18.Radial.ChartDataInnerMid3C40714T22S9735
import N18.Radial.ChartDataInnerMid3C40714T44S9735
import N18.Radial.ChartDataInnerMid3C40714T66S9735
import N18.Radial.ChartDataInnerMid3C42857T0S9735
import N18.Radial.ChartDataInnerMid3C42857T22S9735
import N18.Radial.ChartDataInnerMid3C42857T44S9735
import N18.Radial.ChartDataInnerMid3C42857T66S9735
import N18.Radial.ChartDataInnerMid3C45000T0S9735
import N18.Radial.ChartDataInnerMid3C45000T22S9735
import N18.Radial.ChartDataInnerMid3C45000T44S9735
import N18.Radial.ChartDataInnerMid3C45000T66S9735
import N18.Radial.ChartDataInnerMid3C47142T0S9735
import N18.Radial.ChartDataInnerMid3C47142T22S9735
import N18.Radial.ChartDataInnerMid3C47142T44S9735
import N18.Radial.ChartDataInnerMid3C47142T66S9735
import N18.Radial.ChartDataInnerMid3C49285T0S9735
import N18.Radial.ChartDataInnerMid3C49285T22S9735
import N18.Radial.ChartDataInnerMid3C49285T44S9735
import N18.Radial.ChartDataInnerMid3C49285T66S9735
import N18.Radial.ChartDataInnerMid3C51428T0S9735
import N18.Radial.ChartDataInnerMid3C51428T22S9735
import N18.Radial.ChartDataInnerMid3C51428T44S9735
import N18.Radial.ChartDataInnerMid3C51428T66S9735
import N18.Radial.ChartDataInnerMid3C53571T0S9735
import N18.Radial.ChartDataInnerMid3C53571T22S9735
import N18.Radial.ChartDataInnerMid3C53571T44S9735
import N18.Radial.ChartDataInnerMid3C53571T66S9735
import N18.Radial.ChartDataInnerMid3C55714T0S9735
import N18.Radial.ChartDataInnerMid3C55714T22S9735
import N18.Radial.ChartDataInnerMid3C55714T44S9735
import N18.Radial.ChartDataInnerMid3C55714T66S9735
import N18.Radial.ChartDataInnerMid3C57857T0S9735
import N18.Radial.ChartDataInnerMid3C57857T22S9735
import N18.Radial.ChartDataInnerMid3C57857T44S9735
import N18.Radial.ChartDataInnerMid3C57857T66S9735
import N18.Radial.ChartDataInnerMid3C60000T0S9735
import N18.Radial.ChartDataInnerMid3C60000T22S9735
import N18.Radial.ChartDataInnerMid3C60000T44S9735
import N18.Radial.ChartDataInnerMid3C60000T66S9735

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllMidThree
open Batch Chart.Series

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨9735,[30000,32142,34285,36428,38571,40714,42857,45000,47142,49285,51428,53571,55714,57857,60000],((innerMid_3.t₀ :: innerMid_3.ts).drop 0).take 86⟩

theorem priced0 : Priced innerEngine 85000 150000 true innerMid_3 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C30000T0S9735.result Fast.BlockInnerMid3C30000T22S9735.result) Fast.BlockInnerMid3C30000T44S9735.result) Fast.BlockInnerMid3C30000T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C32142T0S9735.result Fast.BlockInnerMid3C32142T22S9735.result) Fast.BlockInnerMid3C32142T44S9735.result) Fast.BlockInnerMid3C32142T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C34285T0S9735.result Fast.BlockInnerMid3C34285T22S9735.result) Fast.BlockInnerMid3C34285T44S9735.result) Fast.BlockInnerMid3C34285T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C36428T0S9735.result Fast.BlockInnerMid3C36428T22S9735.result) Fast.BlockInnerMid3C36428T44S9735.result) Fast.BlockInnerMid3C36428T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C38571T0S9735.result Fast.BlockInnerMid3C38571T22S9735.result) Fast.BlockInnerMid3C38571T44S9735.result) Fast.BlockInnerMid3C38571T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C40714T0S9735.result Fast.BlockInnerMid3C40714T22S9735.result) Fast.BlockInnerMid3C40714T44S9735.result) Fast.BlockInnerMid3C40714T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C42857T0S9735.result Fast.BlockInnerMid3C42857T22S9735.result) Fast.BlockInnerMid3C42857T44S9735.result) Fast.BlockInnerMid3C42857T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C45000T0S9735.result Fast.BlockInnerMid3C45000T22S9735.result) Fast.BlockInnerMid3C45000T44S9735.result) Fast.BlockInnerMid3C45000T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C47142T0S9735.result Fast.BlockInnerMid3C47142T22S9735.result) Fast.BlockInnerMid3C47142T44S9735.result) Fast.BlockInnerMid3C47142T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C49285T0S9735.result Fast.BlockInnerMid3C49285T22S9735.result) Fast.BlockInnerMid3C49285T44S9735.result) Fast.BlockInnerMid3C49285T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C51428T0S9735.result Fast.BlockInnerMid3C51428T22S9735.result) Fast.BlockInnerMid3C51428T44S9735.result) Fast.BlockInnerMid3C51428T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C53571T0S9735.result Fast.BlockInnerMid3C53571T22S9735.result) Fast.BlockInnerMid3C53571T44S9735.result) Fast.BlockInnerMid3C53571T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C55714T0S9735.result Fast.BlockInnerMid3C55714T22S9735.result) Fast.BlockInnerMid3C55714T44S9735.result) Fast.BlockInnerMid3C55714T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C57857T0S9735.result Fast.BlockInnerMid3C57857T22S9735.result) Fast.BlockInnerMid3C57857T44S9735.result) Fast.BlockInnerMid3C57857T66S9735.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerMid3C60000T0S9735.result Fast.BlockInnerMid3C60000T22S9735.result) Fast.BlockInnerMid3C60000T44S9735.result) Fast.BlockInnerMid3C60000T66S9735.result)

theorem complete : Done innerEngine 85000 150000 true innerMid_3 := by
  apply common
  exact ⟨by decide +kernel, 9735, by decide, priced0⟩


end Chart.Adaptive.AllMidThree
end
end N18.Interpolation.LabelLaw.Ball
