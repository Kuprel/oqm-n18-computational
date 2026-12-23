import N18.Radial.ChartMidDispatchSpur
import N18.Radial.ChartMidDispatchScaleSolve

namespace N18.Radial.Fast.Refine.Latitude.Spur

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


def Honored (p : Sheet 1) (xs : Bids) := ∀ x ∈ xs.toList, Till.less (PriceRows.table p) x 0 = true

def Tagged (v : Level) : Cap → Prop
  | none => True
  | some p => Honored p v.bids

theorem stays (p : Sheet 1) (b : Dispatch.Cart) (x : Note)
    (h : Honored p b.taken) :
    Honored p (Dispatch.move (PriceRows.table p) b x).taken := by
  rw [Dispatch.move]
  split
  · next hx =>
    intro e he
    simp only [Array.toList_push,List.mem_append,List.mem_singleton] at he
    rcases he with he | rfl
    · exact h e he
    · exact hx
  · exact h

theorem sweep (p : Sheet 1) (b : Dispatch.Cart) (xs : List Note)
    (h : Honored p b.taken) :
    Honored p (xs.foldl (Dispatch.move (PriceRows.table p)) b).taken := by
  induction xs generalizing b with
  | nil => exact h
  | cons x xs ih => exact ih _ (stays p b x h)

theorem release (p : Sheet 1) (xs : Bids) :
    Honored p (Dispatch.release xs p).taken := by
  simpa only [Dispatch.release,Array.foldl_toList] using
    sweep p Dispatch.empty xs.toList (by intro e he; simp [Dispatch.empty] at he)

theorem tail (price : Offer) (fuel age : ℕ) (D : Sheet 1) (xs ys : Bids) (vs : List Level) :
    ∃ u, Skip.rounds price 1 4 fuel age D xs ys vs = u ++ vs := by
  induction fuel generalizing age D xs ys vs with
  | zero => exact ⟨[_],rfl⟩
  | succ n ih =>
    rw [Skip.rounds]
    split
    · exact ⟨[_],rfl⟩
    · dsimp only
      split
      · exact ⟨[_],rfl⟩
      · let q := Skip.select price D 1 age xs ys
        let v : Level := ⟨q.active.stock.view,q.active.taken⟩
        obtain ⟨u,h⟩ := ih (if q.rest.isEmpty then 0 else if age = 0 then 4 else age-1)
          (Solve.minus D v.mass) q.active.waiting q.rest (v::vs)
        exact ⟨u ++ [v],h.trans (by simp)⟩

theorem extend (u : List Level) {vs : List Level} {ts : List Cap}
    (h : List.Forall₂ Tagged vs ts) :
    List.Forall₂ Tagged (u ++ vs) (List.replicate u.length none ++ ts) := by
  induction u with
  | nil => exact h
  | cons v u ih =>
    rw [List.length_cons,List.replicate_succ]
    exact .cons trivial ih

end N18.Radial.Fast.Refine.Latitude.Spur
