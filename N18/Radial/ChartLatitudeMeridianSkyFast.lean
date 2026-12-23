import N18.Radial.ChartLatitudeMeridianSkyEq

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

def quick (v : Arch.Range) (d : Plan) (w : Axis → ℚ) (n : ℕ) :=
  let D := (TinyNative.stash Native.table).val
  let b := Sky.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let U := priceKernel v
  Route.accept (TinyNative.stash Pole.tariff).val (TinyNative.stash Wing.capacity).val
    U.read (Balance.cache D v.baseFrame b) (TinyNative.tabulate w).get n

def confirm (P : Ledger.PatchBox) (ss : List Fence) (W : Walk) (w : Axis → ℚ) (n : ℕ) :=
  (plan ss W).valid && quick (frameOf P) (plan ss W) w n

theorem confirm_eq (P : Ledger.PatchBox) (ss : List Fence) (W : Walk) (w : Axis → ℚ) (n : ℕ) :
    confirm P ss W w n = certify P ss W w n := by
  simp only [confirm,quick,sky_eq,certify,cached]

end Grid.Joint
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
