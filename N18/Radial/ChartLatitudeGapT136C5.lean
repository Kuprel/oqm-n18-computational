import N18.Radial.ChartLatitudeSafeguard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.GapT136C5
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨336618,352000,62941,64118,false,589,1564,[338087,339555,341022,342489,343954,345419,346883,348346,349808,351270,352000],[63529,64118]⟩

theorem accepted : Cover.Split.valid block 10600 14000 8 150 = true := by
  rw [← Cover.Split.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Split.paid hp h ht accepted hi he

end Chart.Latitude.GapT136C5
end
end N18.Interpolation.LabelLaw.Ball
