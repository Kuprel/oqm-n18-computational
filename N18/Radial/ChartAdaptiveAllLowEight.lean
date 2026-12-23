import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerLow8C24171T0S5360
import N18.Radial.ChartDataInnerLow8C25257T0S5360
import N18.Radial.ChartDataInnerLow8C35028T0S5360
import N18.Radial.ChartDataInnerLow8C36114T0S5360
import N18.Radial.ChartDataInnerLow8C37200T0S5360
import N18.Radial.ChartDataInnerLow8C38285T0S5360
import N18.Radial.ChartDataInnerLow8C41542T0S5360
import N18.Radial.ChartDataInnerLow8C42628T0S5360
import N18.Radial.ChartDataInnerLow8C43714T0S5360
import N18.Radial.ChartDataInnerLow8C44800T0S5360
import N18.Radial.ChartDataInnerLow8C45885T0S5360
import N18.Radial.ChartDataInnerLow8C46971T0S5360
import N18.Radial.ChartDataInnerLow8C48057T0S5360
import N18.Radial.ChartDataInnerLow8C55657T0S5360
import N18.Radial.ChartDataInnerLow8C56742T0S5360
import N18.Radial.ChartDataInnerLow8C57828T0S5360
import N18.Radial.ChartDataInnerLow8C58914T0S5360
import N18.Radial.ChartDataInnerLow8C60000T0S5360
import N18.Radial.ChartDataInnerLow8C22000T0S4490
import N18.Radial.ChartDataInnerLow8C23085T0S4490
import N18.Radial.ChartDataInnerLow8C25257T0S4490
import N18.Radial.ChartDataInnerLow8C26342T0S4490
import N18.Radial.ChartDataInnerLow8C30685T0S4490
import N18.Radial.ChartDataInnerLow8C31771T0S4490
import N18.Radial.ChartDataInnerLow8C32857T0S4490
import N18.Radial.ChartDataInnerLow8C33942T0S4490
import N18.Radial.ChartDataInnerLow8C35028T0S4490
import N18.Radial.ChartDataInnerLow8C38285T0S4490
import N18.Radial.ChartDataInnerLow8C39371T0S4490
import N18.Radial.ChartDataInnerLow8C40457T0S4490
import N18.Radial.ChartDataInnerLow8C41542T0S4490
import N18.Radial.ChartDataInnerLow8C48057T0S4490
import N18.Radial.ChartDataInnerLow8C49142T0S4490
import N18.Radial.ChartDataInnerLow8C50228T0S4490
import N18.Radial.ChartDataInnerLow8C51314T0S4490
import N18.Radial.ChartDataInnerLow8C52400T0S4490
import N18.Radial.ChartDataInnerLow8C53485T0S4490
import N18.Radial.ChartDataInnerLow8C54571T0S4490
import N18.Radial.ChartDataInnerLow8C55657T0S4490
import N18.Radial.ChartDataInnerLow8C23085T0S3920
import N18.Radial.ChartDataInnerLow8C24171T0S3920
import N18.Radial.ChartDataInnerLow8C26342T0S3920
import N18.Radial.ChartDataInnerLow8C27428T0S3920
import N18.Radial.ChartDataInnerLow8C28514T0S3920
import N18.Radial.ChartDataInnerLow8C29600T0S3920
import N18.Radial.ChartDataInnerLow8C30685T0S3920

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllLowEight
open Batch Chart.Series

set_option maxHeartbeats 25000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨5360,[24171,25257,35028,36114,37200,38285,41542,42628,43714,44800,45885,46971,48057,55657,56742,57828,58914,60000],((innerLow_8.t₀ :: innerLow_8.ts).drop 0).take 16⟩

theorem priced0 : Priced innerEngine 45000 85000 true innerLow_8 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLow8C24171T0S5360.result
  · exact Fast.BlockInnerLow8C25257T0S5360.result
  · exact Fast.BlockInnerLow8C35028T0S5360.result
  · exact Fast.BlockInnerLow8C36114T0S5360.result
  · exact Fast.BlockInnerLow8C37200T0S5360.result
  · exact Fast.BlockInnerLow8C38285T0S5360.result
  · exact Fast.BlockInnerLow8C41542T0S5360.result
  · exact Fast.BlockInnerLow8C42628T0S5360.result
  · exact Fast.BlockInnerLow8C43714T0S5360.result
  · exact Fast.BlockInnerLow8C44800T0S5360.result
  · exact Fast.BlockInnerLow8C45885T0S5360.result
  · exact Fast.BlockInnerLow8C46971T0S5360.result
  · exact Fast.BlockInnerLow8C48057T0S5360.result
  · exact Fast.BlockInnerLow8C55657T0S5360.result
  · exact Fast.BlockInnerLow8C56742T0S5360.result
  · exact Fast.BlockInnerLow8C57828T0S5360.result
  · exact Fast.BlockInnerLow8C58914T0S5360.result
  · exact Fast.BlockInnerLow8C60000T0S5360.result

def piece1 : Patch := ⟨4490,[22000,23085,25257,26342,30685,31771,32857,33942,35028,38285,39371,40457,41542,48057,49142,50228,51314,52400,53485,54571,55657],((innerLow_8.t₀ :: innerLow_8.ts).drop 0).take 16⟩

theorem priced1 : Priced innerEngine 45000 85000 true innerLow_8 piece1 := by
  intro c hc
  simp only [piece1,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLow8C22000T0S4490.result
  · exact Fast.BlockInnerLow8C23085T0S4490.result
  · exact Fast.BlockInnerLow8C25257T0S4490.result
  · exact Fast.BlockInnerLow8C26342T0S4490.result
  · exact Fast.BlockInnerLow8C30685T0S4490.result
  · exact Fast.BlockInnerLow8C31771T0S4490.result
  · exact Fast.BlockInnerLow8C32857T0S4490.result
  · exact Fast.BlockInnerLow8C33942T0S4490.result
  · exact Fast.BlockInnerLow8C35028T0S4490.result
  · exact Fast.BlockInnerLow8C38285T0S4490.result
  · exact Fast.BlockInnerLow8C39371T0S4490.result
  · exact Fast.BlockInnerLow8C40457T0S4490.result
  · exact Fast.BlockInnerLow8C41542T0S4490.result
  · exact Fast.BlockInnerLow8C48057T0S4490.result
  · exact Fast.BlockInnerLow8C49142T0S4490.result
  · exact Fast.BlockInnerLow8C50228T0S4490.result
  · exact Fast.BlockInnerLow8C51314T0S4490.result
  · exact Fast.BlockInnerLow8C52400T0S4490.result
  · exact Fast.BlockInnerLow8C53485T0S4490.result
  · exact Fast.BlockInnerLow8C54571T0S4490.result
  · exact Fast.BlockInnerLow8C55657T0S4490.result

def piece2 : Patch := ⟨3920,[23085,24171,26342,27428,28514,29600,30685],((innerLow_8.t₀ :: innerLow_8.ts).drop 0).take 16⟩

theorem priced2 : Priced innerEngine 45000 85000 true innerLow_8 piece2 := by
  intro c hc
  simp only [piece2,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLow8C23085T0S3920.result
  · exact Fast.BlockInnerLow8C24171T0S3920.result
  · exact Fast.BlockInnerLow8C26342T0S3920.result
  · exact Fast.BlockInnerLow8C27428T0S3920.result
  · exact Fast.BlockInnerLow8C28514T0S3920.result
  · exact Fast.BlockInnerLow8C29600T0S3920.result
  · exact Fast.BlockInnerLow8C30685T0S3920.result

theorem complete : Done innerEngine 45000 85000 true innerLow_8 := by
  apply combine (ws := [piece0,piece1,piece2])
  · decide +kernel
  · decide +kernel
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl
  · exact priced0
  · exact priced1
  · exact priced2

end Chart.Adaptive.AllLowEight
end
end N18.Interpolation.LabelLaw.Ball
