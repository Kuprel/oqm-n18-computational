import N18.Radial.ChartLatitudeFastDesk

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.LowT81C9
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨78347,82207,66429,70000,false,715,970,[79312,80277,81242,82207],[67143,67857,68571,69286,70000]⟩

theorem accepted : Cover.valid block 16600 22800 6 150 = true := by
  rw [← Cover.faster_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.paid hp h ht accepted hi he

end Chart.Latitude.LowT81C9
end
end N18.Interpolation.LabelLaw.Ball
