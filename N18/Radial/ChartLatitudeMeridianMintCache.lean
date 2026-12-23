import N18.Radial.ChartLatitudeMeridianMintFast
import N18.Radial.ChartLatitudeMeridianMintPaid
import N18.Radial.ChartLatitudeMeridianFly
import N18.Radial.ChartLatitudeMeridianMintSpeed
import N18.Radial.ChartTinyArchVaneMatrix
import N18.Radial.ChartFirstInlandArch
import N18.Radial.ChartLatitudeFluxCheck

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
namespace Grid.Joint.Minted
open Pole

def cached (v : Arch.Range) (d : Plan) (w : Axis → ℚ) (n : ℕ) :=
  let D := (TinyNative.stash Native.table).val
  let b := Journal.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let U := priceKernel v
  PlainMint.accept (TinyNative.stash Pole.tariff).val (TinyNative.stash Wing.capacity).val
    U.read (Balance.cache D v.baseFrame b) (TinyNative.tabulate w).get n

theorem cached_eq (v : Arch.Range) (d : Plan) (w : Axis → ℚ) (n : ℕ) :
    cached v d w n =
      accept (Arch.Directed.rawAt highPairs (v.c₁/(3/50)) (v.c₂/(3/50)))
        v.baseFrame (First.Inland.Arch.books v) d w n := by
  have hw : (TinyNative.tabulate w).get = w := funext (Native.get_eq w)
  simp only [cached,priceKernel,Native.stash_eq,hw,build_eq,accept,stored,Arch.Directed.rawAt]

def certify (P : Ledger.PatchBox) (ss : List Fence) (W : Walk) (w : Axis → ℚ) (n : ℕ) :=
  (plan ss W).valid && cached (frameOf P) (plan ss W) w n

theorem mint_eq (P : Ledger.PatchBox) (ss : List Fence) (W : Walk) (w : Axis → ℚ) (n : ℕ) :
    mint P ss W w n = certify P ss W w n := by
  simp only [mint,sweepMint,FastMint.accept_eq,Travel.build,Sky.build,Travel.book_eq,
    certify,cached,← sky_eq]

theorem fly_eq (P : Ledger.PatchBox) (ss : List Fence) (W : Walk) (w : Axis → ℚ) (n : ℕ) :
    fly P ss W w n = certify P ss W w n := by
  rw [← mint_eq]
  simp only [fly,sweepFleet,Sail.build_eq,Sail.cache_eq,mint,sweepMint]

end Grid.Joint.Minted
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
