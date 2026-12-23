import N18.Radial.ChartLatitudeGraded

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.WideT143C4
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨138016,147599,62857,66429,false,715,970,[138975,139934,140893,141851,142809,143768,144726,145684,146642,147599],[63571,64286,65000,65714,66429]⟩

theorem accepted : Cover.Graded.valid [10408,10679,11222,11765,12761,13756,14480,16019,16471,17648,17874,18643,21177] block 21177 15100 7 150 = true := by
  rw [← Cover.Graded.speed_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Graded.paid hp h ht accepted hi he

end Chart.Latitude.WideT143C4
end
end N18.Interpolation.LabelLaw.Ball
