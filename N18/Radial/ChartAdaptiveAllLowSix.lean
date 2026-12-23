import N18.Radial.ChartAdaptiveSublist
import N18.Radial.ChartAdaptiveSector
import N18.Radial.ChartDataInnerLow6C0T0S5770
import N18.Radial.ChartDataInnerLow6C1153T0S5770
import N18.Radial.ChartDataInnerLow6C2307T0S5770
import N18.Radial.ChartDataInnerLow6C3461T0S5770
import N18.Radial.ChartDataInnerLow6C4615T0S5770
import N18.Radial.ChartDataInnerLow6C4615T0S4640
import N18.Radial.ChartDataInnerLow6C5769T0S4640
import N18.Radial.ChartDataInnerLow6C6923T0S4640
import N18.Radial.ChartDataInnerLow6C6923T0S5770
import N18.Radial.ChartDataInnerLow6C8076T0S5770
import N18.Radial.ChartDataInnerLow6C9230T0S5770
import N18.Radial.ChartDataInnerLow6C10384T0S5770
import N18.Radial.ChartDataInnerLow6C11538T0S5770
import N18.Radial.ChartDataInnerLow6C12692T0S5770
import N18.Radial.ChartDataInnerLow6C13846T0S5770
import N18.Radial.ChartDataInnerLow6C15000T0S5770
import N18.Radial.ChartDataInnerLow6C16153T0S5770
import N18.Radial.ChartDataInnerLow6C17307T0S5770
import N18.Radial.ChartDataInnerLow6C18461T0S5770
import N18.Radial.ChartDataInnerLow6C19615T0S5770
import N18.Radial.ChartDataInnerLow6C20769T0S5770
import N18.Radial.ChartDataInnerLow6C21923T0S5770
import N18.Radial.ChartDataInnerLow6C23076T0S5770
import N18.Radial.ChartDataInnerLow6C24230T0S5770
import N18.Radial.ChartDataInnerLow6C25384T0S5770
import N18.Radial.ChartDataInnerLow6C26538T0S5770
import N18.Radial.ChartDataInnerLow6C27692T0S5770
import N18.Radial.ChartDataInnerLow6C28846T0S5770
import N18.Radial.ChartDataInnerLow6C30000T0S5770
import N18.Radial.ChartDataInnerLow6C31153T0S5770
import N18.Radial.ChartDataInnerLow6C32307T0S5770
import N18.Radial.ChartDataInnerLow6C33461T0S5770
import N18.Radial.ChartDataInnerLow6C34615T0S5770
import N18.Radial.ChartDataInnerLow6C35769T0S5770
import N18.Radial.ChartDataInnerLow6C36923T0S5770
import N18.Radial.ChartDataInnerLow6C38076T0S5770
import N18.Radial.ChartDataInnerLow6C39230T0S5770
import N18.Radial.ChartDataInnerLow6C40384T0S5770
import N18.Radial.ChartDataInnerLow6C41538T0S5770
import N18.Radial.ChartDataInnerLow6C42692T0S5770
import N18.Radial.ChartDataInnerLow6C43846T0S5770
import N18.Radial.ChartDataInnerLow6C45000T0S5770
import N18.Radial.ChartDataInnerLow6C46153T0S5770
import N18.Radial.ChartDataInnerLow6C47307T0S5770
import N18.Radial.ChartDataInnerLow6C48461T0S5770
import N18.Radial.ChartDataInnerLow6C49615T0S5770
import N18.Radial.ChartDataInnerLow6C50769T0S5770
import N18.Radial.ChartDataInnerLow6C51923T0S5770
import N18.Radial.ChartDataInnerLow6C53076T0S5770
import N18.Radial.ChartDataInnerLow6C53076T0S4850
import N18.Radial.ChartDataInnerLow6C54230T0S4850
import N18.Radial.ChartDataInnerLow6C55384T0S4850
import N18.Radial.ChartDataInnerLow6C58846T0S4850
import N18.Radial.ChartDataInnerLow6C60000T0S4850
import N18.Radial.ChartDataInnerLow6C55384T0S5770
import N18.Radial.ChartDataInnerLow6C56538T0S5770
import N18.Radial.ChartDataInnerLow6C57692T0S5770
import N18.Radial.ChartDataInnerLow6C58846T0S5770

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.AllLowSix
open Batch Chart.Series

set_option maxHeartbeats 25000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨5770,[0,1153,2307,3461,4615],((innerLow_6.t₀ :: innerLow_6.ts).drop 0).take 14⟩

theorem priced0 : Priced innerEngine 45000 85000 true innerLow_6 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLow6C0T0S5770.result
  · exact Fast.BlockInnerLow6C1153T0S5770.result
  · exact Fast.BlockInnerLow6C2307T0S5770.result
  · exact Fast.BlockInnerLow6C3461T0S5770.result
  · exact Fast.BlockInnerLow6C4615T0S5770.result

def piece1 : Patch := ⟨4640,[4615,5769,6923],((innerLow_6.t₀ :: innerLow_6.ts).drop 0).take 14⟩

theorem priced1 : Priced innerEngine 45000 85000 true innerLow_6 piece1 := by
  intro c hc
  simp only [piece1,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · exact Fast.BlockInnerLow6C4615T0S4640.result
  · exact Fast.BlockInnerLow6C5769T0S4640.result
  · exact Fast.BlockInnerLow6C6923T0S4640.result

def piece2 : Patch := ⟨5770,[6923,8076,9230,10384,11538,12692,13846,15000,16153,17307,18461,19615,20769,21923,23076,24230,25384,26538,27692,28846,30000,31153,32307,33461,34615,35769,36923,38076,39230,40384,41538,42692,43846,45000,46153,47307,48461,49615,50769,51923,53076],((innerLow_6.t₀ :: innerLow_6.ts).drop 0).take 14⟩

theorem priced2 : Priced innerEngine 45000 85000 true innerLow_6 piece2 := by
  intro c hc
  simp only [piece2,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLow6C6923T0S5770.result
  · exact Fast.BlockInnerLow6C8076T0S5770.result
  · exact Fast.BlockInnerLow6C9230T0S5770.result
  · exact Fast.BlockInnerLow6C10384T0S5770.result
  · exact Fast.BlockInnerLow6C11538T0S5770.result
  · exact Fast.BlockInnerLow6C12692T0S5770.result
  · exact Fast.BlockInnerLow6C13846T0S5770.result
  · exact Fast.BlockInnerLow6C15000T0S5770.result
  · exact Fast.BlockInnerLow6C16153T0S5770.result
  · exact Fast.BlockInnerLow6C17307T0S5770.result
  · exact Fast.BlockInnerLow6C18461T0S5770.result
  · exact Fast.BlockInnerLow6C19615T0S5770.result
  · exact Fast.BlockInnerLow6C20769T0S5770.result
  · exact Fast.BlockInnerLow6C21923T0S5770.result
  · exact Fast.BlockInnerLow6C23076T0S5770.result
  · exact Fast.BlockInnerLow6C24230T0S5770.result
  · exact Fast.BlockInnerLow6C25384T0S5770.result
  · exact Fast.BlockInnerLow6C26538T0S5770.result
  · exact Fast.BlockInnerLow6C27692T0S5770.result
  · exact Fast.BlockInnerLow6C28846T0S5770.result
  · exact Fast.BlockInnerLow6C30000T0S5770.result
  · exact Fast.BlockInnerLow6C31153T0S5770.result
  · exact Fast.BlockInnerLow6C32307T0S5770.result
  · exact Fast.BlockInnerLow6C33461T0S5770.result
  · exact Fast.BlockInnerLow6C34615T0S5770.result
  · exact Fast.BlockInnerLow6C35769T0S5770.result
  · exact Fast.BlockInnerLow6C36923T0S5770.result
  · exact Fast.BlockInnerLow6C38076T0S5770.result
  · exact Fast.BlockInnerLow6C39230T0S5770.result
  · exact Fast.BlockInnerLow6C40384T0S5770.result
  · exact Fast.BlockInnerLow6C41538T0S5770.result
  · exact Fast.BlockInnerLow6C42692T0S5770.result
  · exact Fast.BlockInnerLow6C43846T0S5770.result
  · exact Fast.BlockInnerLow6C45000T0S5770.result
  · exact Fast.BlockInnerLow6C46153T0S5770.result
  · exact Fast.BlockInnerLow6C47307T0S5770.result
  · exact Fast.BlockInnerLow6C48461T0S5770.result
  · exact Fast.BlockInnerLow6C49615T0S5770.result
  · exact Fast.BlockInnerLow6C50769T0S5770.result
  · exact Fast.BlockInnerLow6C51923T0S5770.result
  · exact Fast.BlockInnerLow6C53076T0S5770.result

def piece3 : Patch := ⟨4850,[53076,54230,55384,58846,60000],((innerLow_6.t₀ :: innerLow_6.ts).drop 0).take 14⟩

theorem priced3 : Priced innerEngine 45000 85000 true innerLow_6 piece3 := by
  intro c hc
  simp only [piece3,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLow6C53076T0S4850.result
  · exact Fast.BlockInnerLow6C54230T0S4850.result
  · exact Fast.BlockInnerLow6C55384T0S4850.result
  · exact Fast.BlockInnerLow6C58846T0S4850.result
  · exact Fast.BlockInnerLow6C60000T0S4850.result

def piece4 : Patch := ⟨5770,[55384,56538,57692,58846],((innerLow_6.t₀ :: innerLow_6.ts).drop 0).take 14⟩

theorem priced4 : Priced innerEngine 45000 85000 true innerLow_6 piece4 := by
  intro c hc
  simp only [piece4,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl|rfl
  · exact Fast.BlockInnerLow6C55384T0S5770.result
  · exact Fast.BlockInnerLow6C56538T0S5770.result
  · exact Fast.BlockInnerLow6C57692T0S5770.result
  · exact Fast.BlockInnerLow6C58846T0S5770.result

theorem complete : Done innerEngine 45000 85000 true innerLow_6 := by
  apply combine (ws := [piece0,piece1,piece2,piece3,piece4])
  · decide +kernel
  · decide +kernel
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl|rfl
  · exact priced0
  · exact priced1
  · exact priced2
  · exact priced3
  · exact priced4

end Chart.Adaptive.AllLowSix
end
end N18.Interpolation.LabelLaw.Ball
