import N18.Radial.ChartLatitudeSafeguard

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.AscentT72C0
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨392079,403086,60000,62174,false,435,1204,[393183,394285,395387,396489,397590,398690,399790,400889,401988,403086],[60435,60870,61304,61739,62174]⟩

theorem accepted : Cover.Split.valid block 10200 13600 8 150 = true := by
  rw [← Cover.Split.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Split.paid hp h ht accepted hi he

end Chart.Latitude.AscentT72C0
end
end N18.Interpolation.LabelLaw.Ball
