import N18.Radial.ChartLatitudeGroup

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.GroupedT221C9
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨212352,231234,66429,70000,false,715,1940,[214244,216135,218025,219914,221803,223691,225578,227464,229349,231234],[67143,67857,68571,69286,70000]⟩

theorem accepted : Cover.Group.valid block 12600 16200 7 150 = true := by
  rw [← Cover.Group.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Group.paid hp h ht accepted hi he

end Chart.Latitude.GroupedT221C9
end
end N18.Interpolation.LabelLaw.Ball
