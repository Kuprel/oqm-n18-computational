import N18.Radial.ChartLatitudeFluxLinearFare
import N18.Radial.ChartLatitudeFluxExpressProof

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
noncomputable section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 850000

open TinyNative.Delta TinyNative.Delta.Shifted
set_option maxRecDepth 8192

open Curvature Arch.Directed
namespace Ledger

open Pole
namespace Linear

def express (U V : Meter.Kernel) (w : Meter.Slip) :=
  let q := w.span
  let v := Express.compute (TinyNative.stash Native.table).val q.slice
  q.passed && Meter.below (totals v q.floor U) w.low &&
    Meter.below (totals v q.floor V) w.high

def fast (ws : List Meter.Slip) :=
  let U := edge 0
  let V := edge 1
  ws.all (express U V)

theorem express_eq (U V : Meter.Kernel) : express U V = verify U V := by
  funext w
  simp only [express,Express.compute_eq,verify]

theorem fast_eq (ws : List Meter.Slip) : fast ws = accepted ws := by
  simp only [fast,express_eq,accepted]

end Linear

end Ledger

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
