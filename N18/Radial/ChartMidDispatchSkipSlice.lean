import N18.Radial.ChartMidDispatchSkipProof

namespace N18.Radial.Fast.Refine.Skip

open N18.Radial.Fast.Refine.Latitude
open Till (Note Bids)
open Dispatch (Cart Level Balanced Released)
open Tandem (Offer)
open Streaming (Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open Streaming (Running Tracks)

theorem rounds_ok (price : Offer) (ratio : UInt64) (period : ℕ) (zs : List Note)
    (fuel age : ℕ) (D : Sheet 1) (xs ys : Bids) (rest : List Level)
    (h : Running zs D (xs ++ ys)) :
    Streaming.Slice zs (xs ++ ys) (rounds price ratio period fuel age D xs ys rest) rest := by
  induction fuel generalizing age D xs ys rest with
  | zero => exact Streaming.at_end _ _ _ _ h
  | succ n ih =>
    rw [rounds]
    split
    · exact Streaming.at_end _ _ _ _ h
    · dsimp only
      split
      · exact Streaming.at_end _ _ _ _ h
      · let q := select price D ratio age xs ys
        have e := select_ok price D ratio age xs ys
        apply Streaming.released _ _ q.cart _ _ e
        exact ih _ _ q.active.waiting q.rest _ (Streaming.reduce _ _ _ _ h e)

theorem ticket_ok (price : Offer) (ratio : UInt64) (period fuel : ℕ)
    (A : Bin) (zs : List Note) (q : Tracks A.pool A.queue.toList)
    (z : Tracks A.bottom zs) :
    Streaming.Slice zs A.queue (ticket price ratio period fuel A).toList [⟨A.top.view,#[]⟩] := by
  have h : Running zs (Streaming.sum A.pool.view A.bottom.view) (A.queue ++ #[]) := by
    intro i
    rw [Streaming.sum,Sheet.atKey_ok,q i,z i,Array.append_empty,add_comm]
  simp only [ticket,List.toList_toArray]
  simpa only [Array.append_empty] using
    rounds_ok price ratio period zs fuel 0 _ _ _ [⟨A.top.view,#[]⟩] h

end N18.Radial.Fast.Refine.Skip
