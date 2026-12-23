import N18.Radial.ChartMidMeridianPactWing

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.PledgePack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 520000
set_option maxRecDepth 8192



open ParkPack (Tree fees)

variable {rows : Harbor.Sheet} {x y a b : ℕ}

def mild (j : ℕ) : Joint.Shore.Boost :=
  let u := ShorePack.tune j
  ⟨u.n, fun f => if f.l < 361/100000 then u.level f - 1 else u.level f⟩

def soft (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise b j g)
  let t := mild j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Park.prepare v h.baseFrame (First.Inland.Arch.books h) d t.n (fees c)
  d.valid && tracePath js rows P d t n k s U.read v x y a b c

theorem soft_ok (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : soft rows x y a b n j k g js u = true) : Area.Done x y a b := by
  simp only [soft,Bool.and_eq_true] at hc
  have h := certified (P := RoutePack.patch x y a b) (ss := ShorePack.near j) (W := HarborPack.revise b j g)
    (t := mild j) (x := x) (y := y) (a := a) (b := b) (n := n) (k := k) (js := js) (u := u) hv hc.1 (List.Subset.refl (fees u)) hc.2
  intro p u E hp hq ht z m he
  exact h.2 h.1 hp hq ht z m he

end Chart.First.Inland.PledgePack
end
end N18.Interpolation.LabelLaw.Ball
