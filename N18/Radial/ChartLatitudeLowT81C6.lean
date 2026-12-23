import N18.Radial.ChartLatitudeLedger

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.LowT81C6
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨78347,82207,64286,66429,false,715,970,[79312,80277,81242,82207],[65000,65714,66429]⟩

theorem accepted : Cover.valid block 14600 19200 6 150 = true := by
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.paid hp h ht accepted hi he

end Chart.Latitude.LowT81C6
end
end N18.Interpolation.LabelLaw.Ball
