import N18.Radial.ChartLatitudeMeridianFastPath

namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section

namespace Chart.First.Inland.TrimPack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack


open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
set_option maxHeartbeats 520000
set_option maxRecDepth 8192



open ParkPack (Tree fees db Off rise divide edgeAt both)

/-- Reuse a common first pass only when its remaining cell lists are small. -/
@[noinline] def bounded (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise b j g)
  let t := PledgePack.mild j
  let U := ShorePack.matrix a b
  let v := board U.read
  let h := Joint.frameOf P
  let s := Joint.Pledge.fastStart v h.baseFrame (First.Inland.Arch.books h) d t.n (fees c)
  decide (s.lots.length ≤ 8200 ∧ s.seed.main.kept.length ≤ 2100) &&
    (d.valid && CrosswindPack.tracePath js rows P d t n k s U.read v x y a b c)

variable {rows : Harbor.Sheet} {x y a b : ℕ}

theorem bounded_ok (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (h : bounded rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  apply CrosswindPack.wind_okDawn hv n j k g js u
  unfold bounded at h
  exact ((Bool.and_eq_true _ _).mp h).2

def feasible (x y _a b : ℕ) :=
  decide (y-x ≤ (if b ≤ 9000 then 6400 else if b ≤ 21000 then 8000 else 12600))

def path (rows : Harbor.Sheet) (n j k g : ℕ) (js : List ℕ) :
    Tree → ℕ → ℕ → ℕ → ℕ → Bool
  | .leaf ts,x,y,a,b =>
    let s := g*65536
    FoamBillPack.adaptive rows x y a b n [16+s,32784+s,32800+s,32816+s] [k] [⟨y,ts⟩]
  | .above z l r,x,y,a,b =>
    (feasible x y a b && bounded rows x y a b n j k g js (.above z l r)) ||
    (path rows n j k g js l x z a b && path rows n j k g js r z y a b)
  | .across z l r,x,y,a,b =>
    (feasible x y a b && bounded rows x y a b n j k g js (.across z l r)) ||
    (path rows n j k g js l x y a z && path rows n j k g js r x y z b)

def wind (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  path rows n j k g js c x y a b

theorem wind_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wind rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  unfold wind at hc
  induction u generalizing x y a b with
  | leaf ts =>
    rw [path] at hc
    exact FoamBillPack.adaptiveOk hv n _ [k] _ hc
  | above z l r il ir =>
    rw [path,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hc
    rcases hc with h|h
    · exact bounded_ok hv n j k g js _ h.2
    exact Latitude.Dawn.above (il h.1) (ir h.2)
  | across z l r il ir =>
    rw [path,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hc
    rcases hc with h|h
    · exact bounded_ok hv n j k g js _ h.2
    exact Latitude.Dawn.across (il h.1) (ir h.2)

end Chart.First.Inland.TrimPack
end
end N18.Interpolation.LabelLaw.Ball
