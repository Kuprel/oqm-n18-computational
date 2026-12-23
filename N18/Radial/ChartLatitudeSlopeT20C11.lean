import N18.Radial.ChartLatitudeGroup

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.SlopeT20C11
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨250137,262204,66471,70000,false,589,1564,[251648,253158,254667,256176,257684,259191,260698,262204],[67059,67647,68235,68824,69412,70000]⟩

theorem accepted : Cover.Group.valid block 12300 15800 7 150 = true := by
  rw [← Cover.Group.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Group.paid hp h ht accepted hi he

end Chart.Latitude.SlopeT20C11
end
end N18.Interpolation.LabelLaw.Ball
