import N18.Radial.ChartMidDispatchStreamOuter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.BridgeT154C7
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨545652,557257,62414,64828,false,345,1500,[546901,548148,549394,550639,551883,553125,554366,555606,556845,557257],[62759,63103,63448,63793,64138,64483,64828]⟩

theorem accepted : Cover.Split.Streaming.rapid block 9475 12400 10 150 = true := by
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Split.Streaming.paid hp h ht accepted hi he

end Chart.Latitude.BridgeT154C7
end
end N18.Interpolation.LabelLaw.Ball
