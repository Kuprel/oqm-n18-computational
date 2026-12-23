import N18.Radial.ChartLatitudeReserveDepth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.SlopeT52C0
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨274229,286212,60000,62941,false,589,1564,[275729,277229,278728,280226,281723,283220,284716,286212],[60588,61176,61765,62353,62941]⟩

theorem accepted : Cover.ReserveDepth.valid block 10500 14150 7 150 = true := by
  rw [← Cover.ReserveDepth.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.ReserveDepth.paid hp h ht accepted hi he

end Chart.Latitude.SlopeT52C0
end
end N18.Interpolation.LabelLaw.Ball
