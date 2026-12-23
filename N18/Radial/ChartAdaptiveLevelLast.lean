import N18.Radial.ChartAdaptiveResult
import N18.Radial.ChartDataInnerLast0C0T0S10350
import N18.Radial.ChartDataInnerLast0C0T11S10350
import N18.Radial.ChartDataInnerLast0C0T22S10350
import N18.Radial.ChartDataInnerLast0C1666T0S10350
import N18.Radial.ChartDataInnerLast0C1666T11S10350
import N18.Radial.ChartDataInnerLast0C1666T22S10350
import N18.Radial.ChartDataInnerLast0C3333T0S10350
import N18.Radial.ChartDataInnerLast0C3333T11S10350
import N18.Radial.ChartDataInnerLast0C3333T22S10350
import N18.Radial.ChartDataInnerLast0C0T32S7400
import N18.Radial.ChartDataInnerLast0C0T43S7400
import N18.Radial.ChartDataInnerLast0C0T54S7400
import N18.Radial.ChartDataInnerLast0C0T65S7400
import N18.Radial.ChartDataInnerLast0C1666T32S7400
import N18.Radial.ChartDataInnerLast0C1666T43S7400
import N18.Radial.ChartDataInnerLast0C1666T54S7400
import N18.Radial.ChartDataInnerLast0C1666T65S7400
import N18.Radial.ChartDataInnerLast0C3333T32S7400
import N18.Radial.ChartDataInnerLast0C3333T43S7400
import N18.Radial.ChartDataInnerLast0C3333T54S7400
import N18.Radial.ChartDataInnerLast0C3333T65S7400
import N18.Radial.ChartDataInnerLast0C0T77S10350
import N18.Radial.ChartDataInnerLast0C0T88S10350
import N18.Radial.ChartDataInnerLast0C0T99S10350
import N18.Radial.ChartDataInnerLast0C1666T77S10350
import N18.Radial.ChartDataInnerLast0C1666T88S10350
import N18.Radial.ChartDataInnerLast0C1666T99S10350
import N18.Radial.ChartDataInnerLast0C3333T77S10350
import N18.Radial.ChartDataInnerLast0C3333T88S10350
import N18.Radial.ChartDataInnerLast0C3333T99S10350
import N18.Radial.ChartDataInnerLast0C3333T33S10350
import N18.Radial.ChartDataInnerLast0C3333T44S10350
import N18.Radial.ChartDataInnerLast0C3333T55S10350
import N18.Radial.ChartDataInnerLast0C3333T66S10350
import N18.Radial.ChartDataInnerLast0C5000T0S10350
import N18.Radial.ChartDataInnerLast0C5000T11S10350
import N18.Radial.ChartDataInnerLast0C5000T22S10350
import N18.Radial.ChartDataInnerLast0C5000T33S10350
import N18.Radial.ChartDataInnerLast0C5000T44S10350
import N18.Radial.ChartDataInnerLast0C5000T55S10350
import N18.Radial.ChartDataInnerLast0C5000T66S10350
import N18.Radial.ChartDataInnerLast0C5000T77S10350
import N18.Radial.ChartDataInnerLast0C5000T88S10350
import N18.Radial.ChartDataInnerLast0C5000T99S10350

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Adaptive.LevelLast
open Batch Chart.Series

set_option maxHeartbeats 6000000
set_option maxRecDepth 16384

def piece0 : Patch := ⟨10350,[0,1666,3333],((innerLast_0.t₀ :: innerLast_0.ts).drop 0).take 33⟩

theorem priced0 : Priced innerEngine 0 100000 false innerLast_0 piece0 := by
  intro c hc
  simp only [piece0,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C0T0S10350.result Fast.BlockInnerLast0C0T11S10350.result) Fast.BlockInnerLast0C0T22S10350.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C1666T0S10350.result Fast.BlockInnerLast0C1666T11S10350.result) Fast.BlockInnerLast0C1666T22S10350.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C3333T0S10350.result Fast.BlockInnerLast0C3333T11S10350.result) Fast.BlockInnerLast0C3333T22S10350.result)

def piece1 : Patch := ⟨7400,[0,1666,3333],((innerLast_0.t₀ :: innerLast_0.ts).drop 32).take 46⟩

theorem priced1 : Priced innerEngine 0 100000 false innerLast_0 piece1 := by
  intro c hc
  simp only [piece1,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C0T32S7400.result Fast.BlockInnerLast0C0T43S7400.result) Fast.BlockInnerLast0C0T54S7400.result) Fast.BlockInnerLast0C0T65S7400.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C1666T32S7400.result Fast.BlockInnerLast0C1666T43S7400.result) Fast.BlockInnerLast0C1666T54S7400.result) Fast.BlockInnerLast0C1666T65S7400.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C3333T32S7400.result Fast.BlockInnerLast0C3333T43S7400.result) Fast.BlockInnerLast0C3333T54S7400.result) Fast.BlockInnerLast0C3333T65S7400.result)

def piece2 : Patch := ⟨10350,[0,1666,3333],((innerLast_0.t₀ :: innerLast_0.ts).drop 77).take 33⟩

theorem priced2 : Priced innerEngine 0 100000 false innerLast_0 piece2 := by
  intro c hc
  simp only [piece2,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl|rfl
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C0T77S10350.result Fast.BlockInnerLast0C0T88S10350.result) Fast.BlockInnerLast0C0T99S10350.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C1666T77S10350.result Fast.BlockInnerLast0C1666T88S10350.result) Fast.BlockInnerLast0C1666T99S10350.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C3333T77S10350.result Fast.BlockInnerLast0C3333T88S10350.result) Fast.BlockInnerLast0C3333T99S10350.result)

def piece3 : Patch := ⟨10350,[3333,5000],((innerLast_0.t₀ :: innerLast_0.ts).drop 0).take 110⟩

theorem priced3 : Priced innerEngine 0 100000 false innerLast_0 piece3 := by
  intro c hc
  simp only [piece3,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with rfl|rfl
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C3333T0S10350.result Fast.BlockInnerLast0C3333T11S10350.result) Fast.BlockInnerLast0C3333T22S10350.result) Fast.BlockInnerLast0C3333T33S10350.result) Fast.BlockInnerLast0C3333T44S10350.result) Fast.BlockInnerLast0C3333T55S10350.result) Fast.BlockInnerLast0C3333T66S10350.result) Fast.BlockInnerLast0C3333T77S10350.result) Fast.BlockInnerLast0C3333T88S10350.result) Fast.BlockInnerLast0C3333T99S10350.result)
  · exact (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ (Fast.ForTilts.append _ _ _ _ _ _ _ Fast.BlockInnerLast0C5000T0S10350.result Fast.BlockInnerLast0C5000T11S10350.result) Fast.BlockInnerLast0C5000T22S10350.result) Fast.BlockInnerLast0C5000T33S10350.result) Fast.BlockInnerLast0C5000T44S10350.result) Fast.BlockInnerLast0C5000T55S10350.result) Fast.BlockInnerLast0C5000T66S10350.result) Fast.BlockInnerLast0C5000T77S10350.result) Fast.BlockInnerLast0C5000T88S10350.result) Fast.BlockInnerLast0C5000T99S10350.result)

theorem complete : Done innerEngine 0 100000 false innerLast_0 := by
  apply combine (ws := [piece0,piece1,piece2,piece3])
  · decide +kernel
  · decide +kernel
  intro w hw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
  rcases hw with rfl|rfl|rfl|rfl
  · exact priced0
  · exact priced1
  · exact priced2
  · exact priced3

end Chart.Adaptive.LevelLast
end
end N18.Interpolation.LabelLaw.Ball
