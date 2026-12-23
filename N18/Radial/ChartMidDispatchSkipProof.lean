import N18.Radial.ChartMidDispatchSkip
import N18.Radial.ChartMidDispatchTandemProof

namespace N18.Radial.Fast.Refine.Skip

open N18.Radial.Fast.Refine.Latitude
open Till (Note Bids)
open Dispatch (Cart Level Balanced Released)
open Tandem (Offer)
open Streaming (Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def Stage.notes (z : Stage) := z.active.notes ++ z.rest.toList

def Stage.cart (z : Stage) : Cart :=
  { z.active with waiting := z.active.waiting ++ z.rest }

theorem notes_eq (z : Stage) : z.cart.notes = z.notes := by
  simp [Stage.cart,Stage.notes,Dispatch.Cart.notes]

theorem balanced_add (P : PriceRows.Table 1) (ratio : UInt64) (z : Stage) (e : Note)
    (h : Balanced z.active) : Balanced (add P ratio z e).active := by
  rw [add]
  split
  · intro i
    exact (Dispatch.read_one _ _ _).trans ((congrArg (· + Dispatch.unit e i) (h i)).trans
      (Dispatch.total_push _ _ _).symm)
  · exact h
  · exact h

theorem perm_add (P : PriceRows.Table 1) (ratio : UInt64) (z : Stage) (e : Note) :
    (add P ratio z e).notes.Perm (e :: z.notes) := by
  rw [add]
  split
  · exact (Dispatch.perm_take z.active.taken z.active.waiting e).append_right z.rest.toList
  · exact (Dispatch.perm_wait z.active.taken z.active.waiting e).append_right z.rest.toList
  · simp only [Stage.notes,Array.toList_push,← List.append_assoc]
    exact List.perm_append_comm

theorem fold_ok (P : PriceRows.Table 1) (ratio : UInt64)
    (xs : List Note) (z : Stage) (h : Balanced z.active) :
    (xs.foldl (add P ratio) z).notes.Perm (xs ++ z.notes) ∧
      Balanced (xs.foldl (add P ratio) z).active := by
  induction xs generalizing z with
  | nil => exact ⟨List.Perm.refl _,h⟩
  | cons e xs ih =>
    obtain ⟨u,v⟩ := ih _ (balanced_add P ratio z e h)
    exact ⟨u.trans (((perm_add P ratio z e).append_left xs).trans List.perm_middle),v⟩

theorem split_ok (D : Sheet 1) (ratio : UInt64) (xs : Bids) :
    Released xs (split D ratio xs).cart := by
  have h : Balanced start.active := (Dispatch.stop_ok #[]).2
  rw [Released,notes_eq]
  simpa only [Dispatch.Balanced,Stage.cart,split,Array.foldl_toList,show start.notes = [] by rfl,List.append_nil] using
    fold_ok (PriceRows.table D) ratio xs.toList start h

theorem postpone {xs : Bids} {D : Cart} (h : Released xs D) (ys : Bids) :
    Released (xs ++ ys) (Stage.mk D ys).cart := by
  refine ⟨?_,h.2⟩
  rw [notes_eq,Array.toList_append]
  exact h.1.append_right ys.toList

theorem select_ok (price : Offer) (D : Sheet 1) (ratio : UInt64) (age : ℕ) (xs ys : Bids) :
    Released (xs ++ ys) (select price D ratio age xs ys).cart := by
  have b := postpone (Tandem.next_ok price D (xs ++ ys)) #[]
  rw [Array.append_empty] at b
  rw [select]
  split <;> split
  · exact b
  · exact split_ok _ _ _
  · exact b
  · exact postpone (Dispatch.release_ok _ _) _

end N18.Radial.Fast.Refine.Skip
