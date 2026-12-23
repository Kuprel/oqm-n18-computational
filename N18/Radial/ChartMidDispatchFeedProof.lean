import N18.Radial.ChartMidDispatchFeed
import N18.Radial.ChartMidDispatchProof

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark unit total)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Forest (Trees)
variable (P : PriceRows.Table 1)

def sort (xs : Bids) := xs.foldl (add P) empty

theorem pick_eq (w : Two ℤ) (d : Floor) (q : Till.Panel) (a b : Bool) (xs : Bids) :
    sort P (Glen.pick w d q a b xs) = pick P w d q a b (sort P xs) := by
  simp only [sort,Glen.pick,pick,Array.foldl_push]

theorem cover_eq (n : ℕ) (t : Terrace.Tree) (d : Floor) (q : Till.Panel) (xs : Bids) :
    sort P (Glen.cover n t d q xs) = cover P n t d q (sort P xs) := by
  induction n generalizing t d q xs with
  | zero => cases t <;> exact pick_eq _ _ _ _ _ _ _
  | succ n ih =>
    cases t with
    | leaf => exact pick_eq _ _ _ _ _ _ _
    | fork =>
      rw [cover,Glen.cover]
      cases Pith.axis q (Signal.neg q false) (Signal.neg q true) <;>
        simp only [pick_eq,ih]

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem collect_eq (T : Depot.Roots r c) (F : Trees r) (Z : Test r c) (H : Cache 13 Word) :
    sort P (Glen.collect T F Z H) = collect P T F Z H := by
  unfold collect Glen.collect
  change _ = Fin.foldl 13 _ (sort P #[])
  apply fold_through
  intro B i
  apply fold_through
  intro C j
  apply fold_through
  intro D k
  simp only [allFour,cover_eq]

end N18.Radial.Fast.Refine.Latitude.Streaming
