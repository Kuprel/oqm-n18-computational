import N18.Radial.ChartMidDispatchTandem
import N18.Radial.ChartMidDispatchStreaming

namespace N18.Radial.Fast.Refine.Latitude.Tandem

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark Released stop_ok release_ok)
open Streaming (Tracks Slice Running at_end released reduce sum Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem propose_ok (price : Offer) (D A : Sheet 1) (xs : Bids) (n k : ℕ) (B : Sheet 1) :
    Released xs (propose price D A xs n k B) := by
  induction n generalizing k B with
  | zero => exact stop_ok xs
  | succ n ih =>
    rw [propose]
    split
    · exact stop_ok xs
    · split
      · exact release_ok _ _
      · exact ih _ _

theorem next_ok (price : Offer) (D : Sheet 1) (xs : Bids) :
    Released xs (next price D xs) := by
  rw [next]
  split
  · exact release_ok _ _
  · exact propose_ok _ _ _ _ _ _ _

theorem rounds_ok (price : Offer) (zs : List Note) (fuel : ℕ)
    (D : Sheet 1) (xs : Bids) (rest : List Level) (h : Running zs D xs) :
    Streaming.Slice zs xs (rounds price fuel D xs rest) rest := by
  induction fuel generalizing D xs rest with
  | zero => exact at_end _ _ _ _ h
  | succ n ih =>
    rw [rounds]
    split
    · exact at_end _ _ _ _ h
    · dsimp only
      split
      · exact at_end _ _ _ _ h
      · let q := next price D xs
        have e := next_ok price D xs
        apply released _ _ q _ _ e
        exact ih _ _ _ (reduce _ _ _ _ h e)

theorem ticket_ok (price : Offer) (fuel : ℕ)
    (A : Bin) (zs : List Note) (q : Tracks A.pool A.queue.toList)
    (z : Tracks A.bottom zs) :
    Streaming.Slice zs A.queue (ticket price fuel A).toList [⟨A.top.view,#[]⟩] := by
  have h : Running zs (Streaming.sum A.pool.view A.bottom.view) A.queue := by
    intro a
    rw [Streaming.sum,Sheet.atKey_ok,q a,z a,add_comm]
  simp only [ticket,List.toList_toArray]
  exact rounds_ok _ _ _ _ _ _ h


end N18.Radial.Fast.Refine.Latitude.Tandem
