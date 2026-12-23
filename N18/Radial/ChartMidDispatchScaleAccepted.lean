import N18.Radial.ChartMidDispatchScaleQueue

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open First.Rules

theorem accepted_shift {n : ℕ} (price : Offer) (xs : Bids) (q : Sheet 1) (R : Reserve)
    (M : Market) (fuel : ℕ) (p : Sheet n) (cut : ℕ)
    (h : let A := Streaming.sort (PriceRows.table q) xs
         Streaming.settle (Barter.prepare M) q A.bottom.view R M
           (shift price A fuel (gather p cut A.queue)) = true) :
    ∃ n, ∃ V : ByRule.Rule n, Pays V ∧
      score (Dispatch.applied V (Book.empty _) xs.toList) R M = true := by
  obtain ⟨t,z,a,b,w,tr,top,bot⟩ := Streaming.sorted (PriceRows.table q) xs
  let A := Streaming.sort (PriceRows.table q) xs
  have s := shift_ok price A fuel _ z w (gather_ok p cut A.queue) tr
  exact ⟨_,Streaming.certified_patch _ _ _ _ _ _ R M s a b w top bot h⟩

end N18.Radial.Fast.Refine.Latitude.Scale
