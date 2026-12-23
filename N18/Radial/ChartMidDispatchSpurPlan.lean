import N18.Radial.ChartMidDispatchSpurTag

namespace N18.Radial.Fast.Refine.Latitude.Spur

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open Scale (Tray Baskets)

def Sound (b : Plan) := List.Forall₂ Tagged b.levels.toList b.caps.toList

theorem peel_ok (price : Offer) (fuel : ℕ) (bs : List Tray) (D : Sheet 1)
    (xs ys : Bids) (vs : List Level) (ts : List Cap) (h : List.Forall₂ Tagged vs ts) :
    let p := peel price fuel bs D xs ys vs ts
    p.levels = Scale.peel price fuel bs D xs ys vs ∧ Sound p := by
  induction bs generalizing D xs vs ts with
  | nil =>
    simp only [peel,Scale.peel,Sound,List.toList_toArray,true_and]
    obtain ⟨u,e⟩ := tail price fuel 0 D (xs ++ ys) #[] vs
    rw [e,List.length_append,Nat.add_sub_cancel]
    exact extend _ h
  | cons t bs ih =>
    simp only [peel,Scale.peel]
    split
    · exact ih _ _ _ _ h
    · split
      · exact ih _ _ _ _ h
      · exact ih _ _ _ _ (.cons (release _ _) h)

theorem shift_ok (price : Offer) (A : Bin) (fuel : ℕ) (b : Baskets) :
    (shift price A fuel b).levels = Scale.shift price A fuel b ∧
      Sound (shift price A fuel b) := by
  exact peel_ok _ _ _ _ _ _ _ _ (.cons trivial .nil)

theorem atIndex {vs : List Level} {ts : List Cap} (h : List.Forall₂ Tagged vs ts)
    (k : ℕ) (hk : k < vs.length) : Tagged vs[k] (ts[k]?.getD none) := by
  induction h generalizing k with
  | nil => simp at hk
  | cons h hs ih =>
    cases k with
    | zero => exact h
    | succ k => exact ih k (by simpa using hk)

theorem tag (b : Plan) (h : Sound b) (k : Fin b.levels.size) :
    Tagged b.levels[k] (b.caps[k.val]?.getD none) := by
  have a := atIndex h k.val (by simp)
  rw [Array.getElem_toList] at a
  simpa using a

end N18.Radial.Fast.Refine.Latitude.Spur
