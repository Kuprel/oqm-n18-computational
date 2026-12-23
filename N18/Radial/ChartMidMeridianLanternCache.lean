import N18.Radial.ChartMidMeridianLanternPaid
import N18.Radial.ChartLatitudeMeridianMintRegion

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
namespace Grid.Joint.Sharing
open Pole


def sweep (v : Arch.Range) (d : Plan) (ws : List Lantern.Tariff) (n k : ℕ) :=
  let D := (TinyNative.stash Native.table).val
  let b := Sail.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let U := priceKernel v
  Lantern.accept (TinyNative.stash Pole.tariff).val (TinyNative.stash Wing.capacity).val
    U.read (Sail.cache D v.baseFrame b) ws n k

def fly (P : Ledger.PatchBox) (ss : List Fence) (W : Walk)
    (ws : List Lantern.Tariff) (n k : ℕ) :=
  (plan ss W).valid && sweep (frameOf P) (plan ss W) ws n k

theorem sweep_eq (v : Arch.Range) (d : Plan) (ws : List Lantern.Tariff) (n k : ℕ) :
    sweep v d ws n k =
      accept (Arch.Directed.rawAt highPairs (v.c₁/(3/50)) (v.c₂/(3/50)))
        v.baseFrame (First.Inland.Arch.books v) d ws n k := by
  simp only [sweep,Sail.cache_eq,Sail.build_eq,Travel.build,Sky.build,Travel.book_eq,
    ← sky_eq,priceKernel,Native.stash_eq,← build_eq,accept,stored,Arch.Directed.rawAt]

end Grid.Joint.Sharing

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
