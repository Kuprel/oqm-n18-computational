import N18.Radial.ChartLatitudeRun

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.WideT49C4
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨47426,57095,62857,66429,false,715,1940,[49360,51294,53228,55162,57095],[63571,64286,65000,65714,66429]⟩

theorem accepted : Cover.Run.valid block 12600 16400 6 150 = true := by
  rw [← Cover.Run.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Run.paid hp h ht accepted hi he

end Chart.Latitude.WideT49C4
end
end N18.Interpolation.LabelLaw.Ball
