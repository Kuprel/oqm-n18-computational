import N18.Radial.ChartLatitudeQueue

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.SlopeT100C0
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨310041,321885,60000,62941,false,589,1564,[311525,313007,314488,315969,317449,318929,320407,321885],[60588,61176,61765,62353,62941]⟩

theorem accepted : Cover.Queue.valid block 10500 14150 7 150 = true := by
  rw [← Cover.Queue.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Queue.paid hp h ht accepted hi he

end Chart.Latitude.SlopeT100C0
end
end N18.Interpolation.LabelLaw.Ball
