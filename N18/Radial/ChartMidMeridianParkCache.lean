import N18.Radial.ChartMidMeridianSproutData

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.Tiny.Focus
open Bank Mesh Phase Schur Threshold Finset N18.Interpolation.LabelLaw.Ball.Offers


set_option maxHeartbeats 1100000
open TinyNative.Delta TinyNative.Delta.Meridian TinyNative.Delta.Shifted
set_option maxRecDepth 8192
namespace LatitudeBand
open Arch
namespace Grid.Joint.Park
open Pole Minted Lantern



variable {Q : Scenario} {K : Bank.Rates} {A : Set Table} {U : TinyNative.Cells}
    {g : Base} {r : TinyNative.Delta.Rates} {d : Plan} {w : Axis → ℚ}

open Shore

structure Store where
  seed : Tally.State
  lots : List Sprout.Parcel

@[noinline] def prepare (bank : Mint.Board) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (n : ℕ) (ws : List Lantern.Tariff) : Store :=
  let D := (TinyNative.stash Native.table).val
  let b := Sail.build D g r d.ss (tracks d.leg)
  let s := FastMint.loop bank (TinyNative.stash Wing.capacity).val
    (Sail.cache D g b) (fun _ => 0) 0
  let q := Conifer.apply bank (rat g.c.a) (rat g.c.b) ws s n
  ⟨q,Sprout.stock g (tracks d.leg) (Mint.quote bank q.bound.get).get b.aside⟩

def rawSeed (bank : Mint.Board) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (n : ℕ) (ws : List Lantern.Tariff) :=
  let s := FastMint.loop bank Wing.capacity (stored g r d) (fun _ => 0) 0
  Conifer.apply bank (rat g.c.a) (rat g.c.b) ws s n

theorem prepare_eq (bank : Mint.Board) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (n : ℕ) (ws : List Lantern.Tariff) :
    prepare bank g r d n ws =
      ⟨rawSeed bank g r d n ws, (survivors bank g r d.leg (rawSeed bank g r d n ws)).map
        Side.Cove.tag⟩ := by
  have e : Sail.build (TinyNative.stash Native.table).val g r d.ss (tracks d.leg) =
      freeze (bookFor g r d) := by
    simp only [Sail.build_eq,Travel.build,Sky.build,Travel.book_eq,
      ← sky_eq,Native.stash_eq,← build_eq]
  rw [prepare,e,Sail.cache_eq]
  simp only [Native.stash_eq,rawSeed,stored,survivors]
  congr 1
  exact Side.Cove.stock_eq g r _ _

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
    Conifer.run bank U (rat g.c.a) (rat g.c.b) [n] init [discounted xs s]

theorem finish_eq (U U₁ : TinyNative.Cells) (g g₁ : Base)
    (r : TinyNative.Delta.Rates) (d : Plan) (t : Boost) (n : ℕ) (ws xs : List Lantern.Tariff) :
    finish (Mint.board Pole.tariff U₁) U₁ g₁ r d t.level n
      (prepare (Mint.board Pole.tariff U) g r d t.n ws) xs =
      accept U U₁ g g₁ r d t ws xs n := by
  simp only [prepare_eq,finish,Native.stash_eq,Side.Cove.book_eq]
  rfl

end Grid.Joint.Park

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball
