import N18.Radial.ChartMidMeridianPantry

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


def pick (rows : List FareRow) (i z x y a b n j k : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (ShorePack.far b j)
  let t := ShorePack.tune j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Park.prepare v h.baseFrame (First.Inland.Arch.books h) d t.n (costs c)
  d.valid && tracePath js (extract rows i z) P d t n k s U.read v x y a b c

theorem pick_ok {rows : List FareRow} {x y a b : ℕ} (hv : ∀ q ∈ rows, FareRow.valid q)
    (i z n j k : ℕ) (js : List ℕ) (u : Tree)
    (hc : pick rows i z x y a b n j k js u = true) : Area.Done x y a b := by
  simp only [pick,costs_eq] at hc
  exact scout_ok (x := x) (y := y) (a := a) (b := b) (extract_ok hv i z) n j k js u hc

end Chart.First.Inland.ParkPack
end
end N18.Interpolation.LabelLaw.Ball
