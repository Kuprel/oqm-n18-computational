import N18.Radial.ChartLatitudeReserveDepth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.SlopeT68C5
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨286212,298150,62941,66471,false,589,1564,[287707,289201,290694,292187,293678,295170,296660,298150],[63529,64118,64706,65294,65882,66471]⟩

theorem accepted : Cover.ReserveDepth.valid block 11200 14850 7 150 = true := by
  rw [← Cover.ReserveDepth.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.ReserveDepth.paid hp h ht accepted hi he

end Chart.Latitude.SlopeT68C5
end
end N18.Interpolation.LabelLaw.Ball
