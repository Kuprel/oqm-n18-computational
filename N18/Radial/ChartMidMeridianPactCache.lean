import N18.Radial.ChartMidMeridianPactPaid
import N18.Radial.ChartMidMeridianParkCache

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

theorem tag_eq (g : Base) (r : TinyNative.Delta.Rates) (zs : List Tiny.Focus.Patch) :
    (zs.map (Side.sheet g r)).zip ((zs.map Side.Cove.tag).map Sprout.Parcel.level) =
      zs.map (Side.Bond.piece g r) := by
  induction zs with
  | nil => rfl
  | cons B zs ih =>
    rw [List.map_cons,List.map_cons,List.map_cons,List.zip_cons_cons,List.map_cons,ih]
    rfl

@[noinline] def finish (bank : Mint.Board) (U : TinyNative.Cells)
    (g : Base) (r : TinyNative.Delta.Rates) (d : Plan)
    (t : Fence → ℕ) (n : ℕ) (b : Store) (xs : List Lantern.Tariff) :=
  let D := (TinyNative.stash Native.table).val
  let next := d.ss.map (revise t)
  let s := b.seed
  let z := selected g r (Tally.view s).main next
  let ys := Sprout.book D g r b.lots
  let init := Tally.State.mk s.bound (Locker.start z) (Recall.start ys)
  reaches d.u 0 next &&
    Pact.run U bank (Pact.ledger U (ys.zip (b.lots.map Sprout.Parcel.level)))
      (rat g.c.a) (rat g.c.b) (discounted xs s) init n

theorem finish_eq (U U₁ : TinyNative.Cells) (g g₁ : Base)
    (r : TinyNative.Delta.Rates) (d : Plan) (t : Boost) (n : ℕ) (ws xs : List Lantern.Tariff) :
    Pledge.finish (Mint.board Pole.tariff U₁) U₁ g₁ r d t.level n
      (Park.prepare (Mint.board Pole.tariff U) g r d t.n ws) xs =
      Pledge.accept U U₁ g g₁ r d t ws xs n := by
  simp only [Park.prepare_eq,Pledge.finish,Native.stash_eq,Side.Cove.book_eq,tag_eq]
  rfl

end Grid.Joint.Pledge

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
