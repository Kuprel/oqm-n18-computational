import N18.Radial.ChartLatitudeMeridianDuet2
namespace N18.Interpolation.LabelLaw.Ball
open N18.Radial N18.Frames MeasureTheory Set
open scoped RealInnerProductSpace InnerProductSpace
section
namespace Chart.First.Inland.SharePack
open Tiny.Focus Tiny.Focus.LatitudeBand Tiny.Focus.LatitudeBand.Grid Tiny.Focus.Ledger LanternPack
open Joint.Park
open TinyNative.Delta TinyNative.Delta.Shifted TinyNative.Delta.Meridian RoutePack
open ParkPack (Tree fees db Off both)
set_option maxHeartbeats 620000
set_option maxRecDepth 8192

open DuetPack (Check route)

/-- Store data for the whole rectangle separately from the leaf evaluator. -/
structure Stage where
  plan : Tiny.Focus.LatitudeBand.Plan
  boost : Joint.Shore.Boost
  seed : Thunk Store
  feasible : Thunk Bool

@[noinline] def planFor (P : PatchBox) (b j g : ℕ) (ws : List Lantern.Tariff) : Stage :=
  let d := Joint.plan (ShorePack.near j) (HarborPack.revise b j g)
  let t := PledgePack.mild j
  let h := Joint.frameOf P
  let s := Thunk.mk fun _ => Joint.Pledge.fastStart (board (matrix P))
    h.baseFrame (First.Inland.Arch.books h) d t.n ws
  let ok := Thunk.mk fun _ => d.valid &&
    decide (s.get.lots.length ≤ 8200 ∧ s.get.seed.main.kept.length ≤ 2100)
  ⟨d,t,s,ok⟩

def test (rows : Harbor.Sheet) (P : PatchBox)
    (n k : ℕ) (js : List ℕ) (v : Stage) : Check :=
  fun U bank x y a b ts =>
    v.feasible.get && CrosswindPack.seek rows P v.plan v.boost n k
      v.seed.get U bank a b js x y ts

theorem test_eq (rows : Harbor.Sheet) (P : PatchBox)
    (b n j k g : ℕ) (js : List ℕ) (ws : List Lantern.Tariff) :
    test rows P n k js (planFor P b j g ws) =
      DuetPack.engine rows P b n j k g js ws := by rfl

@[noinline] def process (rows : Harbor.Sheet) (P : PatchBox)
    (n k : ℕ) (js : List ℕ) (early late : Stage)
    (x y a b : ℕ) (c : Tree) :=
  let U := ShorePack.matrix a b
  route (test rows P n k (js.take 1) early) (test rows P n k js late)
    U.read (board U.read) x y a b c

def wind (rows : Harbor.Sheet) (x y a b n j k g : ℕ) (js : List ℕ) (c : Tree) :=
  let P := RoutePack.patch x y a b
  let ws := fees c
  process rows P n k js (planFor P b j 0 ws) (planFor P b j g ws) x y a b c

variable {rows : Harbor.Sheet} {x y a b : ℕ}

theorem wind_okDawn (hv : ∀ q ∈ rows, Paid q) (n j k g : ℕ) (js : List ℕ) (u : Tree)
    (hc : wind rows x y a b n j k g js u = true) : Latitude.Dawn.Done x y a b := by
  apply DuetPack.wind_okDawn hv n j k g js u
  simpa only [wind,process,DuetPack.wind,test_eq] using hc

end Chart.First.Inland.SharePack
end
end N18.Interpolation.LabelLaw.Ball
