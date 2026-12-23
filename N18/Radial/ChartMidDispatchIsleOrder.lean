import N18.Radial.ChartMidDispatchIsleDistrict

namespace N18.Radial.Fast.Refine.Latitude.Isle

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open Streaming (sort Accounted)
open LocalSplit (paths)

theorem paths_split (z : ℤ) (n : ℕ) (W : Spacing) (d : Floor) (q : Till.Panel) (xs : Bids) :
    paths z n W d q xs = xs ++ paths z n W d q #[] := by
  simpa only [Array.append_empty] using paths_cat z n W d q xs #[]

theorem lead_eq (m k den : ℕ) (xs ys : Bids) (vs : Array Lot) :
    vs.foldl (Lot.localize m k den) (xs ++ ys) =
      xs ++ vs.foldl (Lot.localize m k den) ys := by
  have t (ls : List Lot) (q : Bids) :
      ls.foldl (Lot.localize m k den) (xs ++ q) =
        xs ++ ls.foldl (Lot.localize m k den) q := by
    induction ls generalizing q with
    | nil => rfl
    | cons v us ih =>
      simp only [List.foldl_cons,Lot.localize,paths_cat]
      exact ih _
  simpa only [Array.foldl_toList] using t vs.toList ys

theorem lead (m k den : ℕ) (xs : Bids) (vs : Array Lot) :
    vs.foldl (Lot.localize m k den) xs =
      xs ++ vs.foldl (Lot.localize m k den) #[] := by
  simpa only [Array.append_empty] using lead_eq m k den xs #[] vs

def revise (P : PriceRows.Table 1) (m k den : ℕ) (xs : Bids) (v : Lot) :=
  if fixed P (v.write m) then v.wide xs else v.localize m k den xs

def Consistent (m k den : ℕ) (A : District) (xs : Bids) :=
  (A.trial m k den).toList.Perm xs.toList

theorem consistent (P : PriceRows.Table 1) (m k den : ℕ)
    (A : District) (xs : Bids) (v : Lot)
    (h : Consistent m k den A xs) :
    Consistent m k den (A.enter P m v) (revise P m k den xs v) := by
  rw [Consistent,District.enter,revise]
  split
  · rw [Consistent,District.trial,lead] at h
    simp only [District.trial,Lot.wide] at *
    rw [lead,paths_split _ _ _ _ _ A.cold,paths_split _ _ _ _ _ xs]
    simp only [Array.toList_append] at h ⊢
    refine List.Perm.trans ?_ (h.append_right _)
    rw [List.append_assoc,List.append_assoc]
    exact List.perm_append_comm.append_left _
  · simp only [District.trial,Array.foldl_push,Lot.localize]
    rw [paths_split _ _ _ _ _ (A.hot.foldl _ _),paths_split _ _ _ _ _ xs]
    simp only [Array.toList_append]
    exact List.Perm.append_right _ h

end N18.Radial.Fast.Refine.Latitude.Isle
