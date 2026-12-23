import N18.Radial.ChartMidMeridianGaleLoop
import N18.Radial.ChartMidMeridianBriskPack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 260000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Pledge
open Pole Minted Lantern Park



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

open Shore

@[noinline] def gale (bank : Mint.Board) (U : TinyNative.Cells)
    (g : Base) (r : TinyNative.Delta.Rates) (d : Plan)
    (t : Fence → ℕ) (n : ℕ) (b : Store) (xs : List Lantern.Tariff) :=
  let D := (TinyNative.stash Native.table).val
  let next := d.ss.map (revise t)
  let s := b.seed
  let z := selected g r (Tally.view s).main next
  let ys := Crate.book D g r b.lots
  let init := Tally.State.mk s.bound (Locker.start z) (Recall.start ys)
  reaches d.u 0 next &&
    Gale.run U bank (Crate.ledger U (ys.zip (b.lots.map Sprout.Parcel.level)))
      (rat g.c.a) (rat g.c.b) (TinyNative.tabulate (Lantern.global [discounted xs s])).get init n

theorem gale_eq (U : TinyNative.Cells)
    (g : Base) (r : TinyNative.Delta.Rates) (d : Plan)
    (t : Fence → ℕ) (n : ℕ) (b : Store) (xs : List Lantern.Tariff) :
    gale (Park.board U) U g r d t n b xs = crate (Park.board U) U g r d t n b xs := by
  simp only [gale,crate,Park.board,Gale.run_eq]

end Grid.Joint.Pledge

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
