import N18.Radial.ChartMidDispatchScaleAmend
import N18.Radial.ChartMidDispatchReachPaid

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


theorem complete_ok (price : Offer) (A : Bin) (fuel : ℕ) (b : Baskets)
    (zs : List Note) (z : Tracks A.bottom zs) (h : Counted b A.queue.toList) :
    Streaming.Slice zs A.queue (complete price A fuel b).toList [⟨A.top.view,#[]⟩] := by
  let D := Streaming.sum b.tail.mass.view A.bottom.view
  have w : Streaming.Running zs D (b.tail.bids ++ #[]) := by
    intro i
    dsimp only [D]
    rw [Streaming.sum,Sheet.atKey_ok,h.1 i,z i,Array.append_empty,add_comm]
  apply amend _ _ _ _ _ h
  simp only [complete,List.toList_toArray]
  simpa only [Array.append_empty] using
    Skip.rounds_ok price 1 4 zs fuel 0 _ _ _
      (b.shelves.toList.map level ++ [⟨A.top.view,#[]⟩]) w

open First.Rules

theorem accepted {n : ℕ} (price : Offer) (xs : Bids) (q : Sheet 1) (R : Reserve)
    (M : Market) (fuel : ℕ) (p : Sheet n) (cut : ℕ)
    (h : let A := Streaming.sort (PriceRows.table q) xs
         Streaming.settle (Barter.prepare M) q A.bottom.view R M
           (complete price A fuel (gather p cut A.queue)) = true) :
    ∃ n, ∃ V : ByRule.Rule n, Pays V ∧
      score (Dispatch.applied V (Book.empty _) xs.toList) R M = true := by
  obtain ⟨t,z,a,b,w,_,top,bot⟩ := Streaming.sorted (PriceRows.table q) xs
  let A := Streaming.sort (PriceRows.table q) xs
  have s := complete_ok price A fuel _ z w (gather_ok p cut A.queue)
  exact ⟨_,Streaming.certified_patch _ _ _ _ _ _ R M s a b w top bot h⟩

end N18.Radial.Fast.Refine.Latitude.Scale
