import N18.Radial.ChartMidDispatchReach
import N18.Radial.ChartMidDispatchSlopeSite

namespace N18.Radial.Fast.Refine.Latitude.Reach

open Till (Note Bids Panel line branch row square)
open N18.Interpolation.LabelLaw.Ball.Chart
open Signal (neg)
open Dispatch (applied)
open Streaming (sort)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open LocalSplit (paths prepared debit site debit_eq)

variable {r : Fin 13 → ℕ} {c : ℕ}

def details (R : Rules) (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := row T Z.signed i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let d := Posting.ground H i W
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          let u := R.atPair g
          paths u.z (min u.depth Z.depth) W (Terrace.baseLine (g.1 && g.2) d)
            (square i A j k g) E) D) C) B) #[]

theorem details_ok (R : Rules) (P : PriceRows.Table 1) (T : Depot.Roots r c)
    (Z : Test r c) (H : Cache 13 Word) (m : ℕ) (h : Z.depth ≤ m) :
    sort P (details R T Z H) = collect R P T
      (Forest.prepare (r:=r) (c:=c) Z.board Z.dy m) Z H := by
  unfold details collect
  change _ = Fin.foldl 13 _ (sort P #[])
  apply fold_through
  intro B i
  apply fold_through
  intro C j
  apply fold_through
  intro D k
  simp only [allFour,Forest.prepare,keep_ok,cache_ok,Forest.spacing_eq Z,← prepared _ P _ m (le_trans (min_le_right _ _) h)]

variable {n : ℕ}

def enter (R : Rules) (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word)
    (V : ByRule.Rule n) (B : Book n) (x : Cell r c) :=
  let W := Z.spacing x
  let u := R.atPair x.1
  debit V u.z (min u.depth Z.depth) W (Test.guarantee H x W) (site T Z x) B

def account (R : Rules) (Z : Test r c) (H : Cache 13 Word) (V : ByRule.Rule n) :=
  walk (enter R (Depot.board (r:=r) (c:=c) Z.board) Z H V) (Book.empty n)

theorem record (R : Rules) (T : Depot.Roots r c) (Z : Test r c) (H : Cache 13 Word)
    (V : ByRule.Rule n) :
    applied V (Book.empty _) (details R T Z H).toList =
      walk (enter R T Z H V) (Book.empty n) := by
  let f (xs : Bids) := applied V (Book.empty n) xs.toList
  unfold details walk
  change f _ = Fin.foldl 13 _ (f #[])
  apply fold_through
  intro B i
  apply fold_through
  intro C j
  apply fold_through
  intro D k
  simp only [allFour,f,debit_eq,enter,site,Posting.ground,ShortProduct.Bolt.mul_eq,
    ShortProduct.mul_eq]
  rfl

end N18.Radial.Fast.Refine.Latitude.Reach
