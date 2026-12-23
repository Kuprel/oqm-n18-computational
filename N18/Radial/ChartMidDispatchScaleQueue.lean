import N18.Radial.ChartMidDispatchScalePeel

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


theorem reversed (ts : List Tray) : (items ts.reverse).Perm (items ts) := by
  induction ts with
  | nil => exact List.Perm.refl _
  | cons t ts ih =>
    rw [List.reverse_cons,items,List.flatMap_append,List.flatMap_singleton]
    exact (ih.append_right _).trans List.perm_append_comm

theorem queue {A : Bin} {b : Baskets} (h : Counted b A.queue.toList) :
    (staged b.shelves.toList.reverse #[] b.tail.bids).toList.Perm A.queue.toList := by
  simp only [staged,Array.toList_append,List.nil_append]
  exact ((reversed _).append_right _).trans (List.perm_append_comm.trans h.2.2)

theorem shift_ok (price : Offer) (A : Bin) (fuel : ℕ) (b : Baskets)
    (zs : List Note) (z : Tracks A.bottom zs) (h : Counted b A.queue.toList)
    (u : Tracks A.pool A.queue.toList) :
    Streaming.Slice zs A.queue (shift price A fuel b).toList [⟨A.top.view,#[]⟩] := by
  let D := Streaming.sum A.pool.view A.bottom.view
  have p := queue (A:=A) h
  have w : Streaming.Running zs D (staged b.shelves.toList.reverse #[] b.tail.bids) := by
    intro i
    dsimp only [D]
    rw [Streaming.sum,Sheet.atKey_ok,u i,z i,Dispatch.total_permute p i,add_comm]
  obtain ⟨v,vs,e,a,c,l⟩ := peel_ok price fuel _ _ _ _ [⟨A.top.view,#[]⟩] zs w
  exact ⟨v,vs,e,a,c,l.trans p⟩

end N18.Radial.Fast.Refine.Latitude.Scale
