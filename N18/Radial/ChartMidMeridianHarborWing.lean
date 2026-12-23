import N18.Radial.ChartMidMeridianHarborScout

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.HarborPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192



open ParkPack (Tree fees db Off rise divide edgeAt both)


variable {rows : Harbor.Sheet} {x y a b : ℕ}

def reshape (h : ℕ) (f : Fence) :=
  let limit : ℚ := (if h % 16 = 1 then 722 else if h % 16 = 2 then 1444
    else if h % 16 = 3 then 2166 else if h % 16 = 4 then 2888
    else if h % 16 = 5 then 3610 else if h % 16 = 6 then 5054
    else if h % 16 = 7 then 9852 else 0) / 1000000
  if f.l < limit then {f with n := f.n+1} else f

def revise (b j g : ℕ) (L : Tiny.Focus.Leg) :=
  (ShorePack.far b j L).map (reshape g)
def wing (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (revise b j g)
  let t := ShorePack.tune j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Park.prepare v h.baseFrame (First.Inland.Arch.books h) d t.n (fees c)
  d.valid && tracePath js rows P d t n k s U.read v x y a b c

theorem wing_ok (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wing rows x y a b n j k g js u = true) : Area.Done x y a b := by
  simp only [wing,Bool.and_eq_true] at hc
  have h := certified (P := RoutePack.patch x y a b) (ss := ShorePack.near j) (W := revise b j g)
    (t := ShorePack.tune j) (x := x) (y := y) (a := a) (b := b) (n := n) (k := k) (js := js) (u := u) hv hc.1 (List.Subset.refl (fees u)) hc.2
  intro p u E hp hq ht z m he
  exact h.2 h.1 hp hq ht z m he

end Chart.First.Inland.HarborPack
end
end N18.Interpolation.LabelLaw.Ball
