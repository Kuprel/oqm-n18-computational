import N18.Radial.ChartLatitudeSafeguard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.AscentT30C5
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨368784,382125,62174,64783,false,435,1204,[369899,371013,372126,373240,374352,375464,376576,377687,378797,379907,381016,382125],[62609,63043,63478,63913,64348,64783]⟩

theorem accepted : Cover.Split.valid block 10400 13900 8 150 = true := by
  rw [← Cover.Split.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Split.paid hp h ht accepted hi he

end Chart.Latitude.AscentT30C5
end
end N18.Interpolation.LabelLaw.Ball
