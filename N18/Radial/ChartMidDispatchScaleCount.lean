import N18.Radial.ChartMidDispatchScaleInsert

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


def Counted (b : Baskets) (xs : List Note) :=
  Fine b.tail ∧ (∀ u ∈ b.shelves.toList, Fine u) ∧
    (b.tail.bids.toList ++ items b.shelves.toList).Perm xs

theorem put_ok (b : Baskets) (i : ℕ) (e : Note) {xs : List Note}
    (h : Counted b xs) : Counted (b.put i e) (e :: xs) := by
  rw [Baskets.put]
  split
  · next p =>
    obtain ⟨f,v⟩ := insert_at b.shelves.toList e (i-1) (by simp; omega) h.2.1
    simp only [Counted,Array.toList_modify]
    exact ⟨h.1,f,(v.append_left b.tail.bids.toList).trans
      (List.perm_middle.trans (h.2.2.cons e))⟩
  · refine ⟨push_fine h.1 e,h.2.1,?_⟩
    change ((b.tail.bids.push e).toList ++ items b.shelves.toList).Perm _
    rw [Array.toList_push,List.append_assoc,List.singleton_append]
    exact List.perm_middle.trans (h.2.2.cons e)

theorem flush (n : ℕ) : items (List.replicate n fresh) = [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change items (List.replicate n fresh) = []
    exact ih

theorem initial (n : ℕ) : Counted (fill n) [] := by
  simp only [Counted,fill,Array.toList_replicate,flush,List.append_nil]
  exact ⟨fresh_fine,fun u h => by rw [(List.mem_replicate.mp h).2]; exact fresh_fine,List.Perm.refl _⟩

end N18.Radial.Fast.Refine.Latitude.Scale
