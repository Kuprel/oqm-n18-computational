import N18.Radial.ChartLatitudeMeridianRecallFast
import N18.Radial.ChartMidMeridianRecallLoopProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint
open Pole

theorem recall_eq (P : Ledger.PatchBox) (ss : List Fence) (W : Walk) (w : Axis → ℚ) (n : ℕ) :
    recall P ss W w n = certify P ss W w n := by
  simp only [recall,sweepRecall,Recall.accept_eq,sky_eq,certify,cached]

end Grid.Joint
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
