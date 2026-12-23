import N18.Radial.ChartLatitudeGroup

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.SlopeT0C2
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨235000,238032,61176,65882,false,589,1564,[236516,238032],[61765,62353,62941,63529,64118,64706,65294,65882]⟩

theorem accepted : Cover.Group.valid block 11600 15000 7 150 = true := by
  rw [← Cover.Group.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Group.paid hp h ht accepted hi he

end Chart.Latitude.SlopeT0C2
end
end N18.Interpolation.LabelLaw.Ball
