import N18.Radial.ChartLatitudeQueue

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.AscentT30C0
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨368784,382125,60000,62174,false,435,1204,[369899,371013,372126,373240,374352,375464,376576,377687,378797,379907,381016,382125],[60435,60870,61304,61739,62174]⟩

theorem accepted : Cover.Queue.valid block 10100 13650 7 150 = true := by
  rw [← Cover.Queue.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Queue.paid hp h ht accepted hi he

end Chart.Latitude.AscentT30C0
end
end N18.Interpolation.LabelLaw.Ball
