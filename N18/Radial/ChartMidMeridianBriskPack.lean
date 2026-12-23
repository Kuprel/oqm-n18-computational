import N18.Radial.ChartMidMeridianCratePack
import N18.Radial.ChartMidMeridianBriskLoop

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

@[noinline] def fastStart (bank : Mint.Board) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (n : ℕ) (ws : List Lantern.Tariff) : Store :=
  let D := (TinyNative.stash Native.table).val
  let b := Brisk.build D g r d.ss (tracks d.leg)
  let s := FastMint.loop bank (TinyNative.stash Wing.capacity).val
    (Sail.cache D g b) (fun _ => 0) 0
  let q := Brisk.run bank (rat g.c.a) (rat g.c.b) (TinyNative.tabulate (Lantern.global ws)).get s n
  ⟨q,Sprout.stock g (tracks d.leg) (Mint.quote bank q.bound.get).get b.aside⟩

theorem fastStart_eq (bank : Mint.Board) (g : Base) (r : TinyNative.Delta.Rates)
    (d : Plan) (n : ℕ) (ws : List Lantern.Tariff) :
    fastStart bank g r d n ws = Park.prepare bank g r d n ws := by
  simp only [fastStart, Park.prepare,Brisk.build_eq,Brisk.run_eq,Conifer.apply]

end Grid.Joint.Pledge

end LatitudeBand

end Chart.Tiny.Focus

namespace Chart.First.Inland.CratePack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 520000
set_option maxRecDepth 8192



open ParkPack (Tree fees db Off rise divide edgeAt both)

variable {rows : Harbor.Sheet} {x y a b : ℕ}

def swift (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise b j g)
  let t := PledgePack.mild j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Pledge.fastStart v h.baseFrame (First.Inland.Arch.books h) d t.n (fees c)
  d.valid && tracePath js rows P d t n k s U.read v x y a b c

theorem swift_ok (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : swift rows x y a b n j k g js u = true) : Area.Done x y a b := by
  apply wing_ok hv n j k g js u
  simpa only [swift,wing,Joint.Pledge.fastStart_eq] using hc

end Chart.First.Inland.CratePack
end
end N18.Interpolation.LabelLaw.Ball
