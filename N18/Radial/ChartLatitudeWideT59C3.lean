import N18.Radial.ChartLatitudeGraded

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.WideT59C3
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨57095,60961,62143,65714,false,715,1940,[59028,60961],[62857,63571,64286,65000,65714]⟩

theorem accepted : Cover.Graded.valid [11500,11800,12400,13000,14100,15200,16000,17700,18200,19500,19750,20600,23400] block 23400 16200 6 150 = true := by
  rw [← Cover.Graded.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Graded.paid hp h ht accepted hi he

end Chart.Latitude.WideT59C3
end
end N18.Interpolation.LabelLaw.Ball
