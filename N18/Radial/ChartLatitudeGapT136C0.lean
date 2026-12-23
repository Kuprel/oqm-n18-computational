import N18.Radial.ChartLatitudeDirectReserve

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.GapT136C0
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨336618,352000,60000,61176,false,589,782,[337353,338087,338821,339555,340289,341022,341756,342489,343222,343954,344687,345419,346151,346883,347615,348346,349077,349808,350539,351270,352000],[60588,61176]⟩

theorem accepted : Cover.ReserveDepth.valid block 10300 13600 8 150 = true := by
  rw [← Cover.ReserveDepth.direct_eq]
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.ReserveDepth.paid hp h ht accepted hi he

end Chart.Latitude.GapT136C0
end
end N18.Interpolation.LabelLaw.Ball
