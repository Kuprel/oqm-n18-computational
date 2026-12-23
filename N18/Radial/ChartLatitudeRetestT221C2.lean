import N18.Radial.ChartLatitudeReserveDepth

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.RetestT221C2
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨212352,231234,61429,62857,false,715,970,[213298,214244,215189,216135,217080,218025,218970,219914,220859,221803,222747,223691,224635,225578,226521,227464,228407,229349,230292,231234],[62143,62857]⟩

theorem accepted : Cover.ReserveDepth.valid block 10900 14250 7 150 = true := by
  rw [← Cover.ReserveDepth.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.ReserveDepth.paid hp h ht accepted hi he

end Chart.Latitude.RetestT221C2
end
end N18.Interpolation.LabelLaw.Ball
