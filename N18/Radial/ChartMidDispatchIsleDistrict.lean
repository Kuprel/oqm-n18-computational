import N18.Radial.ChartMidDispatchIsleFaces

namespace N18.Radial.Fast.Refine.Latitude.Isle

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open Till (Panel row square)
open LocalSplit (paths post)
open Streaming (sort)

theorem post_cat (W : Spacing) (d : Floor) (q : Till.Panel) (xs ys : Bids) :
    LocalSplit.post W d q (xs ++ ys) = xs ++ LocalSplit.post W d q ys := by
  apply Array.toList_inj.mp
  simp [LocalSplit.post,Glen.pick]

theorem paths_cat (z : ℤ) (n : ℕ) (W : Spacing) (d : Floor) (q : Till.Panel) (xs ys : Bids) :
    paths z n W d q (xs ++ ys) = xs ++ paths z n W d q ys := by
  induction n generalizing W d q ys with
  | zero => exact post_cat _ _ _ _ _
  | succ n ih =>
    rw [paths,paths]
    cases LocalSplit.choose z q (Signal.neg q false) (Signal.neg q true) <;>
      simp only [post_cat,ih]

structure Lot where
  spacing : Spacing
  floor : Floor
  choice : Reach.Limit
  x : Till.Panel
  y : Till.Panel

def Lot.write (m : ℕ) (v : Lot) : Batch :=
  ⟨⟨v.choice.z,min v.choice.depth m⟩,Terrace.prepare m v.spacing ⟨0,0⟩,v.floor,v.x,v.y⟩

def Lot.wide (v : Lot) (xs : Bids) :=
  paths v.choice.z 0 v.spacing v.floor (Border.shared v.x v.y) xs

def Lot.localize (m k den : ℕ) (xs : Bids) (v : Lot) :=
  paths v.choice.z (min v.choice.depth m) v.spacing v.floor (pick k den v.x v.y) xs

structure District where
  cold : Bids
  hot : Array Lot

def District.write (P : PriceRows.Table 1) (m : ℕ) (b : District) : Stock :=
  ⟨sort P b.cold,b.hot.map (Lot.write m)⟩

def District.enter (P : PriceRows.Table 1) (m : ℕ) (b : District) (v : Lot) : District :=
  if fixed P (v.write m) then
    ⟨v.wide b.cold,b.hot⟩
  else ⟨b.cold,b.hot.push v⟩

def District.trial (m k den : ℕ) (b : District) :=
  b.hot.foldl (Lot.localize m k den) b.cold

def start : District := ⟨#[],#[]⟩

theorem enter_ok (P : PriceRows.Table 1) (m : ℕ) (b : District) (v : Lot) :
    (b.enter P m v).write P m = feed P (v.write m) (b.write P m) := by
  rw [District.enter,feed]
  split
  · simp only [District.write,Lot.wide,Lot.write]
    rw [LocalSplit.prepared v.choice.z P 0 m (Nat.zero_le m) v.spacing v.floor ⟨0,0⟩]
  · simp only [District.write,Array.map_push]

theorem trial_ok (P : PriceRows.Table 1) (m k den : ℕ) (b : District) :
    sort P (b.trial m k den) = load P k den (b.write P m) := by
  simp only [District.trial,load,District.write,Array.foldl_map]
  suffices ∀ (ls : List Lot) (xs : Bids),
      sort P (ls.foldl (Lot.localize m k den) xs) =
        ls.foldl (fun D u => process P k den D (u.write m)) (sort P xs) by
    simpa only [Array.foldl_toList] using this b.hot.toList b.cold
  intro ls
  induction ls with
  | nil => intro xs; rfl
  | cons v vs ih =>
    intro xs
    rw [List.foldl_cons,List.foldl_cons,ih]
    simp only [Lot.localize,Lot.write,process]
    rw [LocalSplit.prepared v.choice.z P _ m (min_le_right _ _) v.spacing v.floor ⟨0,0⟩]

end N18.Radial.Fast.Refine.Latitude.Isle
