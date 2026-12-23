import N18.Radial.ChartMidDispatchScaleCount

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


theorem sweep (f : Note → ℕ) (xs ys : List Note) (b : Baskets)
    (h : Counted b ys) :
    Counted (xs.foldl (fun B e => B.put (f e) e) b) (xs ++ ys) := by
  induction xs generalizing b ys with
  | nil => exact h
  | cons x xs ih =>
    obtain ⟨u,v,w⟩ := ih _ _ (put_ok _ (f x) x h)
    exact ⟨u,v,w.trans List.perm_middle⟩

theorem gather_ok {n : ℕ} (p : Sheet n) (cut : ℕ) (xs : Bids) :
    Counted (gather p cut xs) xs.toList := by
  simpa only [gather,Array.foldl_toList,List.append_nil] using
    sweep (rank (PriceRows.table p) cut) xs.toList [] _ (initial (n-cut-2))

theorem valid (v : Tray) (h : Fine v) : Dispatch.Valid (level v) := h

theorem ordered (vs : List Tray) : Dispatch.listed (vs.map level) = items vs := by
  induction vs with
  | nil => rfl
  | cons x xs ih =>
    change x.bids.toList ++ Dispatch.listed (xs.map level) = x.bids.toList ++ items xs
    rw [ih]

theorem amend (zs : List Note) (xs : Bids) (b : Baskets) (rest all : List Level)
    (h : Counted b xs.toList)
    (t : Streaming.Slice zs b.tail.bids all (b.shelves.toList.map level ++ rest)) :
    Streaming.Slice zs xs all rest := by
  obtain ⟨x,ys,hx,run,hv,hp⟩ := t
  refine ⟨x,ys ++ b.shelves.toList.map level,by rw [List.append_assoc,hx],run,?_,?_⟩
  · intro v hv'
    rcases List.mem_append.mp hv' with p|p
    · exact hv _ p
    obtain ⟨w,m,rfl⟩ := List.mem_map.mp p
    exact valid w (h.2.1 _ m)
  · rw [Dispatch.listed,List.flatMap_append]
    change (x.bids.toList ++ (Dispatch.listed ys ++ Dispatch.listed (b.shelves.toList.map level))).Perm _
    rw [ordered,← List.append_assoc]
    exact (hp.append_right _).trans h.2.2

end N18.Radial.Fast.Refine.Latitude.Scale
