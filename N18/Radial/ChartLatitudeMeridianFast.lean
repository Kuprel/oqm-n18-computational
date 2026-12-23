import N18.Radial.ChartLatitudeMeridianVerified
import N18.Radial.ChartLatitudeMeridianVault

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

namespace Grid
open Pole

theorem vault_eq (D : TinyNative.Key → TinyNative.Node) (t c : TinyNative.Vec)
    (U : TinyNative.Cells) (b : Journal.Book) (w : Axis → ℚ) (n : ℕ) :
    Vault.loop D t c U b w n = Journal.loop D t c U b w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Vault.loop,Journal.loop,ih]
    rfl

def fast (U : Meter.Kernel) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (w : Axis → ℚ) (n : ℕ) :=
  let D := (TinyNative.stash Native.table).val
  let b := Journal.build D g r d.ss (tracks d.leg)
  Vault.accept D (TinyNative.stash Pole.tariff).val (TinyNative.stash Wing.capacity).val
    U.read b (TinyNative.tabulate w).get n

theorem fast_eq (U : Meter.Kernel) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (w : Axis → ℚ) (n : ℕ) : fast U g r d w n = passes U.read g r d w n := by
  rw [← verified_eq]
  simp only [fast,verified,Vault.accept,Journal.accept,vault_eq]
  rfl

end Grid

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
