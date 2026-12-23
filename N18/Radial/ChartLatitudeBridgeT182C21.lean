import N18.Radial.ChartMidDispatchStreamOuter

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Latitude.BridgeT182C21
open Mesh


set_option maxRecDepth 16384
set_option maxHeartbeats 2500000

def block : Chart.Series.Block :=
  ⟨557257,568754,67241,70000,false,345,1500,[558494,559730,560964,562198,563430,564661,565890,567118,568345,568754],[67586,67931,68276,68621,68966,69310,69655,70000]⟩

theorem accepted : Cover.Split.Streaming.rapid block 10100 13200 10 150 = true := by
  native_decide

theorem paid {p t : ℝ} {E : Set Frame} (hp : 1/2 ≤ p)
    (h : p ∈ Icc (53/100:ℝ) (107/200)) (ht : t ∈ Icc (0:ℝ) 1)
    (hi : block.owns (bias p) t) (he : Shape E) : Bridge.paid hp h.2 ht E :=
  Cover.Split.Streaming.paid hp h ht accepted hi he

end Chart.Latitude.BridgeT182C21
end
end N18.Interpolation.LabelLaw.Ball
