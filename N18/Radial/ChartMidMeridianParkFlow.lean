import N18.Radial.ChartMidMeridianParkPack

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.ParkPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192


def pond (rows : List FareRow) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan) (t : Joint.Shore.Boost)
    (n k : ℕ) (s : Store) : TinyNative.Cells → Mint.Board → ℕ → ℕ → ℕ → ℕ → Tree → Bool
  | U, bank, x, y, a, b, .leaf ts =>
    let R := RoutePack.patch x y a b
    decide (y < 990000) && within P R && LanternPack.valid rows y a b n x ts &&
      Joint.Park.finish bank U (Joint.frameOf R).baseFrame (First.Inland.Arch.books (Joint.frameOf P))
        d t.level k s (ts.map Stamp.tariff)
  | U, bank, x, y, a, b, .above z l r =>
    pond rows P d t n k s U bank x z a b l &&
    pond rows P d t n k s U bank z y a b r
  | _, _, x, y, a, b, .across z l r =>
    let V := ShorePack.matrix a z
    let W := ShorePack.matrix z b
    pond rows P d t n k s V.read (board V.read) x y a z l &&
    pond rows P d t n k s W.read (board W.read) x y z b r


theorem pond_eq (rows : List FareRow) (P : PatchBox) (d : Tiny.Focus.LatitudeBand.Plan) (t : Joint.Shore.Boost)
    (n k : ℕ) (s : Store) (U : TinyNative.Cells) (v : Mint.Board) (x y a b : ℕ) (u : Tree) :
    pond rows P d t n k s U v x y a b u =
      runAt rows P d t n k s U v x y a b u := by
  induction u generalizing x y a b U v with
  | leaf => rfl
  | above z l r il ir =>
    rw [pond,runAt,il,ir]
  | across z l r il ir =>
    rw [pond,runAt]
    rw [il,ir]
    rfl

def flow (rows : List FareRow) (x y a b n j k : ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (ShorePack.far b j)
  let t := ShorePack.tune j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Park.prepare v h.baseFrame (First.Inland.Arch.books h) d t.n (fees c)
  d.valid && pond rows P d t n k s U.read v x y a b c

theorem flow_ok {x y a b : ℕ} {rows : List FareRow} (hv : ∀ q ∈ rows, FareRow.valid q)
    (n j k : ℕ) (u : Tree) (hc : flow rows x y a b n j k u = true) :
    Area.Done x y a b := by
  simp only [flow,pond_eq] at hc
  exact ParkPack.ok (x := x) (y := y) (a := a) (b := b) hv n j k u hc

end Chart.First.Inland.ParkPack
end
end N18.Interpolation.LabelLaw.Ball
