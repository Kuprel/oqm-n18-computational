import N18.Radial.ChartMidDispatchScale
import N18.Radial.ChartMidDispatchSkipSlice

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


def Fine (u : Tray) := Tracks u.mass u.bids.toList

def items (xs : List Tray) := xs.flatMap (fun u => u.bids.toList)

theorem fresh_fine : Fine fresh := Streaming.start

theorem push_fine {u : Tray} (h : Fine u) (e : Note) : Fine (push u e) :=
  Streaming.track_push h e

theorem insert_at (xs : List Tray) (e : Note) (k : ℕ) (hk : k < xs.length)
    (h : ∀ u ∈ xs, Fine u) :
    (∀ u ∈ xs.modify k (push · e), Fine u) ∧
      (items (xs.modify k (push · e))).Perm (e :: items xs) := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    have u : Fine x := h x (List.mem_cons_self ..)
    have r : ∀ v ∈ xs, Fine v := fun v m => h v (List.mem_cons_of_mem x m)
    cases k with
    | zero =>
      simp only [List.modify_cons,items,List.flatMap_cons]
      constructor
      · simpa using And.intro (push_fine u e) r
      · change ((x.bids.push e).toList ++ items xs).Perm (e :: (x.bids.toList ++ items xs))
        rw [Array.toList_push,List.append_assoc,List.singleton_append]
        exact List.perm_middle
    | succ k =>
      obtain ⟨a,b⟩ := ih k (by simpa using hk) r
      simp only [List.modify_cons,items,List.flatMap_cons]
      exact ⟨by simpa using And.intro u a,
        (b.append_left x.bids.toList).trans List.perm_middle⟩

end N18.Radial.Fast.Refine.Latitude.Scale
