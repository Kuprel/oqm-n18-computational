import N18.Radial.ChartLatitudeQueue

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.AscentT30C17
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨368784,382125,67391,70000,false,435,1806,[370456,372126,373796,375464,377131,378797,380462,382125],[67826,68261,68696,69130,69565,70000]⟩

theorem accepted : Cover.Queue.valid block 11700 15300 7 150 = true := by
  rw [← Cover.Queue.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Queue.paid hp h ht accepted hi he

end Chart.Latitude.AscentT30C17
end
end N18.Interpolation.LabelLaw.Ball
