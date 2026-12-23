import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerLow7C0T0S3960
import N18.Radial.ChartDataInnerLow7C785T0S3960
import N18.Radial.ChartDataInnerLow7C3928T0S3960
import N18.Radial.ChartDataInnerLow7C4714T0S3960
import N18.Radial.ChartDataInnerLow7C6285T0S3960
import N18.Radial.ChartDataInnerLow7C7071T0S3960
import N18.Radial.ChartDataInnerLow7C7857T0S3960
import N18.Radial.ChartDataInnerLow7C8642T0S3960
import N18.Radial.ChartDataInnerLow7C9428T0S3960
import N18.Radial.ChartDataInnerLow7C10214T0S3960
import N18.Radial.ChartDataInnerLow7C13357T0S3960
import N18.Radial.ChartDataInnerLow7C14142T0S3960
import N18.Radial.ChartDataInnerLow7C14928T0S3960
import N18.Radial.ChartDataInnerLow7C16500T0S3960
import N18.Radial.ChartDataInnerLow7C17285T0S3960
import N18.Radial.ChartDataInnerLow7C18071T0S3960
import N18.Radial.ChartDataInnerLow7C18857T0S3960
import N18.Radial.ChartDataInnerLow7C19642T0S3960
import N18.Radial.ChartDataInnerLow7C20428T0S3960
import N18.Radial.ChartDataInnerLow7C21214T0S3960
import N18.Radial.ChartDataInnerLow7C22000T0S3960
import N18.Radial.ChartDataInnerLow7C10214T0S3470
import N18.Radial.ChartDataInnerLow7C11000T0S3470
import N18.Radial.ChartDataInnerLow7C11785T0S3470
import N18.Radial.ChartDataInnerLow7C12571T0S3470
import N18.Radial.ChartDataInnerLow7C13357T0S3470
import N18.Radial.ChartDataInnerLow7C14928T0S3470
import N18.Radial.ChartDataInnerLow7C15714T0S3470
import N18.Radial.ChartDataInnerLow7C5500T0S3170
import N18.Radial.ChartDataInnerLow7C6285T0S3170
import N18.Radial.ChartDataInnerLow7C15714T0S3150
import N18.Radial.ChartDataInnerLow7C16500T0S3150
import N18.Radial.ChartDataInnerLow7C1571T0S2910
import N18.Radial.ChartDataInnerLow7C2357T0S2910
import N18.Radial.ChartDataInnerLow7C3142T0S2910
import N18.Radial.ChartDataInnerLow7C4714T0S2855
import N18.Radial.ChartDataInnerLow7C5500T0S2855
import N18.Radial.ChartDataInnerLow7C785T0S2650
import N18.Radial.ChartDataInnerLow7C1571T0S2650
import N18.Radial.ChartDataInnerLow7C3142T0S2650
import N18.Radial.ChartDataInnerLow7C3928T0S2650

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllLowSeven
open Batch Chart.Series

set_option maxHeartbeats 25000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨3960,[0,785,3928,4714,6285,7071,7857,8642,9428,10214,13357,14142,14928,16500,17285,18071,18857,19642,20428,21214,22000],((innerLow_7.t₀ :: innerLow_7.ts).drop 0).take 23⟩

theorem priced0 : Priced innerEngine 45000 85000 true innerLow_7 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLow7C0T0S3960.result
  · exact Fast.BlockInnerLow7C785T0S3960.result
  · exact Fast.BlockInnerLow7C3928T0S3960.result
  · exact Fast.BlockInnerLow7C4714T0S3960.result
  · exact Fast.BlockInnerLow7C6285T0S3960.result
  · exact Fast.BlockInnerLow7C7071T0S3960.result
  · exact Fast.BlockInnerLow7C7857T0S3960.result
  · exact Fast.BlockInnerLow7C8642T0S3960.result
  · exact Fast.BlockInnerLow7C9428T0S3960.result
  · exact Fast.BlockInnerLow7C10214T0S3960.result
  · exact Fast.BlockInnerLow7C13357T0S3960.result
  · exact Fast.BlockInnerLow7C14142T0S3960.result
  · exact Fast.BlockInnerLow7C14928T0S3960.result
  · exact Fast.BlockInnerLow7C16500T0S3960.result
  · exact Fast.BlockInnerLow7C17285T0S3960.result
  · exact Fast.BlockInnerLow7C18071T0S3960.result
  · exact Fast.BlockInnerLow7C18857T0S3960.result
  · exact Fast.BlockInnerLow7C19642T0S3960.result
  · exact Fast.BlockInnerLow7C20428T0S3960.result
  · exact Fast.BlockInnerLow7C21214T0S3960.result
  · exact Fast.BlockInnerLow7C22000T0S3960.result

def piece1 : Patch := ⟨3470,[10214,11000,11785,12571,13357,14928,15714],((innerLow_7.t₀ :: innerLow_7.ts).drop 0).take 23⟩

theorem priced1 : Priced innerEngine 45000 85000 true innerLow_7 piece1 := by
  intro c hc
  simp only [piece1,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLow7C10214T0S3470.result
  · exact Fast.BlockInnerLow7C11000T0S3470.result
  · exact Fast.BlockInnerLow7C11785T0S3470.result
  · exact Fast.BlockInnerLow7C12571T0S3470.result
  · exact Fast.BlockInnerLow7C13357T0S3470.result
  · exact Fast.BlockInnerLow7C14928T0S3470.result
  · exact Fast.BlockInnerLow7C15714T0S3470.result

def piece2 : Patch := ⟨3170,[5500,6285],((innerLow_7.t₀ :: innerLow_7.ts).drop 0).take 23⟩

theorem priced2 : Priced innerEngine 45000 85000 true innerLow_7 piece2 := by
  intro c hc
  simp only [piece2,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact Fast.BlockInnerLow7C5500T0S3170.result
  · exact Fast.BlockInnerLow7C6285T0S3170.result

def piece3 : Patch := ⟨3150,[15714,16500],((innerLow_7.t₀ :: innerLow_7.ts).drop 0).take 23⟩

theorem priced3 : Priced innerEngine 45000 85000 true innerLow_7 piece3 := by
  intro c hc
  simp only [piece3,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact Fast.BlockInnerLow7C15714T0S3150.result
  · exact Fast.BlockInnerLow7C16500T0S3150.result

def piece4 : Patch := ⟨2910,[1571,2357,3142],((innerLow_7.t₀ :: innerLow_7.ts).drop 0).take 23⟩

theorem priced4 : Priced innerEngine 45000 85000 true innerLow_7 piece4 := by
  intro c hc
  simp only [piece4,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · exact Fast.BlockInnerLow7C1571T0S2910.result
  · exact Fast.BlockInnerLow7C2357T0S2910.result
  · exact Fast.BlockInnerLow7C3142T0S2910.result

def piece5 : Patch := ⟨2855,[4714,5500],((innerLow_7.t₀ :: innerLow_7.ts).drop 0).take 23⟩

theorem priced5 : Priced innerEngine 45000 85000 true innerLow_7 piece5 := by
  intro c hc
  simp only [piece5,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact Fast.BlockInnerLow7C4714T0S2855.result
  · exact Fast.BlockInnerLow7C5500T0S2855.result

def piece6 : Patch := ⟨2650,[785,1571,3142,3928],((innerLow_7.t₀ :: innerLow_7.ts).drop 0).take 23⟩

theorem priced6 : Priced innerEngine 45000 85000 true innerLow_7 piece6 := by
  intro c hc
  simp only [piece6,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLow7C785T0S2650.result
  · exact Fast.BlockInnerLow7C1571T0S2650.result
  · exact Fast.BlockInnerLow7C3142T0S2650.result
  · exact Fast.BlockInnerLow7C3928T0S2650.result

theorem complete : Done innerEngine 45000 85000 true innerLow_7 := by
  apply combine (ws := [piece0,piece1,piece2,piece3,piece4,piece5,piece6])
  · decide +kernel
  · decide +kernel
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact priced0
  · exact priced1
  · exact priced2
  · exact priced3
  · exact priced4
  · exact priced5
  · exact priced6

end Chart.Adaptive.AllLowSeven
end
end N18.Interpolation.LabelLaw.Ball
