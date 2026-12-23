import N18.Radial.ChartLatitudeMeridianCurrent
import N18.Radial.ChartLatitudeMeridianWind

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

@[noinline] def savedGale (bank : Mint.Board) (U : TinyNative.Cells)
    (g : Base) (r : TinyNative.Delta.Rates) (d : Plan)
    (t : Fence → ℕ) (n : ℕ) (b : Store) (xs : List Lantern.Tariff) :=
  let D := (TinyNative.stash Native.table).val
  let next := d.ss.map (revise t)
  let s := b.seed
  let z := CachedRing.make D g r (Tally.view s).main next
  let ys := Crate.book D g r b.lots
  let init := Tally.State.mk s.bound (Locker.start z) (Recall.start ys)
  reaches d.u 0 next &&
    Gale.run U bank (Crate.ledger U (ys.zip (b.lots.map Sprout.Parcel.level)))
      (rat g.c.a) (rat g.c.b) (TinyNative.tabulate (Lantern.global [discounted xs s])).get init n

theorem saved_eq : savedGale = gale := by
  funext bank U g r d t n b xs
  simp only [savedGale, gale, CachedRing.make_eq, Shore.selected]

end Grid.Joint.Pledge

end LatitudeBand

end Chart.Tiny.Focus
end
end N18.Interpolation.LabelLaw.Ball

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.WhorlPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 520000
set_option maxRecDepth 8192



open ParkPack (Tree fees db Off rise divide edgeAt both)

def examine (rows : Harbor.Sheet) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan)
    (t : Joint.Shore.Boost) (n k : ℕ) (s : Store) (U : TinyNative.Cells) (bank : Mint.Board)
    (x y a b : ℕ) (ts : List Stamp) :=
    let R := RoutePack.patch x y a b
    decide (y < 990000) && within P R && HarborPack.valid rows y a b n x ts &&
      Joint.Pledge.savedGale bank U (Joint.frameOf R).baseFrame (First.Inland.Arch.books (Joint.frameOf P))
        d t.level k s (ts.map Stamp.tariff)

def seek (rows : Harbor.Sheet) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan)
    (t : Joint.Shore.Boost) (n k : ℕ) (s : Store) (U : TinyNative.Cells)
    (v : Mint.Board) (a b : ℕ) : List ℕ → ℕ → ℕ → List Stamp → Bool
  | [], _, _, _ => false
  | j :: js, x, y, ts =>
    examine rows P d (rise t (j%10)) n k s U v x y a b ts ||
      if js.isEmpty then false else
      if j < 10 then seek rows P d t n k s U v a b js x y ts else
      let z := edgeAt x ts
      seek rows P d t n k s U v a b js x z (ts.take (divide ts)) &&
      seek rows P d t n k s U v a b js z y (ts.drop (divide ts))

def tracePath (js : List ℕ) (rows : Harbor.Sheet) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan) (t : Joint.Shore.Boost)
    (n k : ℕ) (s : Store) : TinyNative.Cells → Mint.Board → ℕ → ℕ → ℕ → ℕ → Tree → Bool
  | U, bank, x, y, a, b, .leaf ts => seek rows P d t n k s U bank a b js x y ts
  | U, bank, x, y, a, b, .above z l r =>
    tracePath js rows P d t n k s U bank x z a b l &&
    tracePath js rows P d t n k s U bank z y a b r
  | _, _, x, y, a, b, .across z l r =>
    let V := ShorePack.matrix a z
    let W := ShorePack.matrix z b
    tracePath js rows P d t n k s V.read (board V.read) x y a z l &&
    tracePath js rows P d t n k s W.read (board W.read) x y z b r


theorem seek_eq (rows : Harbor.Sheet) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan)
    (t : Joint.Shore.Boost) (n k : ℕ) (s : Store) (U : TinyNative.Cells)
    (a b : ℕ) (js : List ℕ) (x y : ℕ) (ts : List Stamp) :
    seek rows P d t n k s U (board U) a b js x y ts =
      GalePack.seek rows P d t n k s U (board U) a b js x y ts := by
  induction js generalizing x y ts with
  | nil => rfl
  | cons _ _ ih =>
    simp only [seek,GalePack.seek,examine,GalePack.examine,Joint.Pledge.saved_eq,ih]

theorem trace_eq (js : List ℕ) (rows : Harbor.Sheet) (P : PatchBox)
    (d : Tiny.Focus.LatitudeBand.Plan) (t : Joint.Shore.Boost)
    (n k : ℕ) (s : Store) (U : TinyNative.Cells)
    (x y a b : ℕ) (u : Tree) :
    tracePath js rows P d t n k s U (board U) x y a b u =
      GalePack.tracePath js rows P d t n k s U (board U) x y a b u := by
  induction u generalizing U x y a b with
  | leaf ts => exact seek_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _
  | above z l r il ir =>
    simp only [tracePath,GalePack.tracePath,il,ir]
  | across z l r il ir =>
    simp only [tracePath,GalePack.tracePath,il,ir]

variable {rows : Harbor.Sheet} {x y a b : ℕ}

def wind (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise b j g)
  let t := PledgePack.mild j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Pledge.fastStart v h.baseFrame (First.Inland.Arch.books h) d t.n (fees c)
  d.valid && tracePath js rows P d t n k s U.read v x y a b c

theorem wind_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wind rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  apply GalePack.wind_okDawn hv n j k g js u
  simpa only [wind,GalePack.wind,trace_eq] using hc

end Chart.First.Inland.WhorlPack

end
end N18.Interpolation.LabelLaw.Ball
