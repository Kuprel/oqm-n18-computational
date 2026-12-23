import N18.Radial.ChartMidDispatchMass

namespace N18.Radial.Fast.Refine.Latitude.Dispatch

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def Cart.notes (D : Cart) := D.taken.toList ++ D.waiting.toList

def Balanced (D : Cart) := ∀ a, D.stock.view.atKey 0 a = total D.taken.toList a

def Prepared (D : Cart) := ∀ a, D.stock.view.atKey 0 a = total D.notes a

theorem perm_wait (x y : Bids) (e : Note) :
    (x.toList ++ (y.push e).toList).Perm (e :: (x.toList ++ y.toList)) := by
  simp only [Array.toList_push,← List.append_assoc]
  exact List.perm_append_comm

theorem perm_take (x y : Bids) (e : Note) :
    ((x.push e).toList ++ y.toList).Perm (e :: (x.toList ++ y.toList)) := by
  simp only [Array.toList_push,List.append_assoc,List.singleton_append]
  exact List.perm_middle

theorem perm_enter (D : Cart) (e : Note) : (enter D e).notes.Perm (e :: D.notes) := by
  rw [enter]
  split
  · exact perm_take _ _ _
  · exact perm_wait _ _ _

theorem prepared_enter (D : Cart) (e : Note) (h : Prepared D) :
    Prepared (enter D e) := by
  intro a
  rw [total_permute (perm_enter D e)]
  have r : (enter D e).stock = Till.deposit D.stock 0 e := by
    rw [enter]
    split <;> rfl
  rw [r,read_one,h]
  simp [total,add_comm]

theorem perm_move (P : PriceRows.Table 1) (D : Cart) (e : Note) :
    (move P D e).notes.Perm (e :: D.notes) := by
  rw [move]
  split
  · exact perm_take _ _ _
  · exact perm_wait _ _ _

theorem balanced_move (P : PriceRows.Table 1) (D : Cart) (e : Note) (h : Balanced D) :
    Balanced (move P D e) := by
  intro a
  rw [move]
  split
  · exact (read_one D.stock e a).trans ((congrArg (· + unit e a) (h a)).trans
      (total_push _ _ _).symm)
  · exact h a

theorem fold_step (f : Cart → Note → Cart) (S : Cart → Prop)
    (p : ∀ D e, (f D e).notes.Perm (e :: D.notes))
    (q : ∀ D e, S D → S (f D e)) (xs : List Note) (D : Cart) (h : S D) :
    (xs.foldl f D).notes.Perm (xs ++ D.notes) ∧ S (xs.foldl f D) := by
  induction xs generalizing D with
  | nil => exact ⟨List.Perm.refl _,h⟩
  | cons e xs ih =>
    obtain ⟨u,v⟩ := ih (f D e) (q D e h)
    exact ⟨u.trans (((p D e).append_left xs).trans List.perm_middle),v⟩

theorem prepare_ok (xs : Bids) :
    (prepare xs).notes.Perm xs.toList ∧ Prepared (prepare xs) := by
  have h : Prepared empty := by
    intro a
    simp [empty,Chunks.view_zero,initial,Cart.notes,total]
  simpa only [Array.foldl_toList,show empty.notes = [] by rfl,List.append_nil,prepare] using
    fold_step enter Prepared perm_enter prepared_enter xs.toList empty h

def Released (xs : Bids) (q : Cart) := q.notes.Perm xs.toList ∧ Balanced q

theorem release_ok (xs : Bids) (P : Sheet 1) : Released xs (release xs P) := by
  have h : Balanced empty := by
    intro a
    simp [empty,Chunks.view_zero,initial,total]
  simpa only [Array.foldl_toList,show empty.notes = [] by rfl,List.append_nil,release,Released] using
    fold_step (move (PriceRows.table P)) Balanced (perm_move _) (balanced_move _) xs.toList empty h

theorem stop_ok (xs : Bids) : Released xs { empty with waiting := xs } := by
  refine ⟨List.Perm.refl _,?_⟩
  intro a
  simp [empty,Chunks.view_zero,initial,total]

end N18.Radial.Fast.Refine.Latitude.Dispatch
