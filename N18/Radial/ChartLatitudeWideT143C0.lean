import N18.Radial.ChartLatitudeRun

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.WideT143C0
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨138016,147599,60000,62857,false,715,970,[138975,139934,140893,141851,142809,143768,144726,145684,146642,147599],[60714,61429,62143,62857]⟩

theorem accepted : Cover.Run.valid block 11400 14950 7 150 = true := by
  rw [← Cover.Run.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Run.paid hp h ht accepted hi he

end Chart.Latitude.WideT143C0
end
end N18.Interpolation.LabelLaw.Ball
