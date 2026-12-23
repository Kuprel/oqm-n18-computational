import N18.Radial.ChartLatitudeRun

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.WideT153C0
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨147599,159081,60000,62857,false,715,970,[148557,149514,150472,151429,152386,153343,154299,155256,156212,157169,158125,159081],[60714,61429,62143,62857]⟩

theorem accepted : Cover.Run.valid block 11300 14900 7 150 = true := by
  rw [← Cover.Run.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Run.paid hp h ht accepted hi he

end Chart.Latitude.WideT153C0
end
end N18.Interpolation.LabelLaw.Ball
