import N18.Radial.ChartMidDispatchScaleFull
import N18.Radial.ChartMidDispatchScaleShift

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open Streaming (Running)

def staged (ts : List Tray) (xs ys : Bids) :=
  xs ++ (items ts).toArray ++ ys

theorem staged_nil (xs ys : Bids) : staged [] xs ys = xs ++ ys := by simp [staged,items]

theorem staged_cons (t : Tray) (ts : List Tray) (xs ys : Bids) :
    staged (t::ts) xs ys = staged ts (xs ++ t.bids) ys := by
  apply Array.toList_inj.mp
  simp [staged,items]

theorem staged_ok (ts : List Tray) (xs ys : Bids) (P : Sheet 1) :
    Dispatch.Released (staged ts xs ys)
      { Dispatch.release xs P with waiting := staged ts (Dispatch.release xs P).waiting ys } := by
  have h := Dispatch.release_ok xs P
  refine ⟨?_,h.2⟩
  simpa only [Dispatch.Cart.notes,staged,Array.toList_append,List.append_assoc] using
    (h.1.append_right (items ts).toArray.toList).append_right ys.toList

theorem peel_ok (price : Offer) (fuel : ℕ) (ts : List Tray) (D : Sheet 1)
    (xs ys : Bids) (vs : List Level) (zs : List Note)
    (h : Running zs D (staged ts xs ys)) :
    Streaming.Slice zs (staged ts xs ys) (peel price fuel ts D xs ys vs).toList vs := by
  induction ts generalizing D xs vs with
  | nil =>
    rw [staged_nil] at h
    rw [peel,staged_nil,List.toList_toArray]
    have j := Skip.rounds_ok price 1 4 zs fuel 0 D (xs ++ ys) #[] vs
    rw [Array.append_empty] at j
    exact j h
  | cons t ts ih =>
    rw [staged_cons] at h ⊢
    rw [peel]
    dsimp only
    split
    · exact ih _ _ _ h
    · split
      · exact ih _ _ _ h
      · let q := Dispatch.release (xs ++ t.bids) (price D)
        let z := { q with waiting := staged ts q.waiting ys }
        have e := staged_ok ts (xs ++ t.bids) ys (price D)
        apply Streaming.released _ _ z _ _ e
        exact ih _ _ _ (Streaming.reduce _ _ _ _ h e)

end N18.Radial.Fast.Refine.Latitude.Scale
