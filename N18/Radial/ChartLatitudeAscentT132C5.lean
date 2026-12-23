import N18.Radial.ChartLatitudeTimber

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.AscentT132C5
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨424924,435752,62174,64783,false,435,1204,[426009,427094,428179,429262,430345,431428,432510,433591,434672,435752],[62609,63043,63478,63913,64348,64783]⟩

theorem accepted : Cover.Split.valid block 10500 14000 8 150 = true := by
  rw [← Cover.Split.route_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Split.paid hp h ht accepted hi he

end Chart.Latitude.AscentT132C5
end
end N18.Interpolation.LabelLaw.Ball
