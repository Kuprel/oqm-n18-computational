import N18.Radial.ChartMidMeridianJourneyProof
import N18.Radial.ChartLatitudeMeridianMintRun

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

def sweepMint (v : Arch.Range) (d : Plan) (w : Axis → ℚ) (n : ℕ) :=
  let D := (TinyNative.stash Native.table).val
  let b := Travel.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let U := priceKernel v
  FastMint.accept (TinyNative.stash Pole.tariff).val (TinyNative.stash Wing.capacity).val
    U.read (Balance.cache D v.baseFrame b) (TinyNative.tabulate w).get n

def mint (P : Ledger.PatchBox) (ss : List Fence) (W : Walk) (w : Axis → ℚ) (n : ℕ) :=
  (plan ss W).valid && sweepMint (frameOf P) (plan ss W) w n

end Grid.Joint
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
