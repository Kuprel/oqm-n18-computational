import N18.Radial.ChartLatitudeMeridianJointPaid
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
namespace Grid.Joint
open Pole

def priceKernel (v : Arch.Range) :=
  TinyNative.Delta.Directed.raw (TinyNative.stash Native.table).val
    (lowPairs.map (Pole.Native.entry true)) (highPairs.map (Pole.Native.entry false))
    (v.c₁/(3/50)) (v.c₂/(3/50))

def cached (v : Arch.Range) (d : Plan) (w : Axis → ℚ) (n : ℕ) :=
  let D := (TinyNative.stash Native.table).val
  let b := Journal.build D v.baseFrame (First.Inland.Arch.books v) d.ss (tracks d.leg)
  let U := priceKernel v
  Route.accept (TinyNative.stash Pole.tariff).val (TinyNative.stash Wing.capacity).val
    U.read (Balance.cache D v.baseFrame b) (TinyNative.tabulate w).get n

theorem cached_eq (v : Arch.Range) (d : Plan) (w : Axis → ℚ) (n : ℕ) :
    cached v d w n =
      accept (Arch.Directed.rawAt highPairs (v.c₁/(3/50)) (v.c₂/(3/50)))
        v.baseFrame (First.Inland.Arch.books v) d w n := by
  have hw : (TinyNative.tabulate w).get = w := funext (Native.get_eq w)
  simp only [cached,priceKernel,Native.stash_eq,hw,build_eq,accept,stored,Arch.Directed.rawAt]

def frameOf (P : Ledger.PatchBox) : Arch.Range :=
  ⟨P.small,P.large,P.lo,P.hi,false⟩

def plan (ss : List Fence) (W : Walk) : Plan := ⟨1,ss,W,Leg.limit⟩

def certify (P : Ledger.PatchBox) (ss : List Fence) (W : Walk) (w : Axis → ℚ) (n : ℕ) :=
  (plan ss W).valid && cached (frameOf P) (plan ss W) w n

end Grid.Joint
end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
