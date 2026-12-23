import N18.Radial.ChartLatitudeBounded

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.AscentT172C11
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨446517,458284,64783,67391,false,435,1204,[447590,448662,449734,450805,451875,452945,454014,455083,456151,457218,458284],[65217,65652,66087,66522,66957,67391]⟩

theorem accepted : Cover.Split.valid block 10800 14300 8 150 = true := by
  rw [← Cover.Split.clear_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Split.paid hp h ht accepted hi he

end Chart.Latitude.AscentT172C11
end
end N18.Interpolation.LabelLaw.Ball
