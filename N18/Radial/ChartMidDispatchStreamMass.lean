import N18.Radial.ChartMidDispatchFeedProof

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable (P : PriceRows.Table 1)

def Upper (e : Note) := e.stocked = true ∧ Till.less P e 0 = true
def Lower (e : Note) := e.stocked = true ∧ e.value = 0

def Tracks (D : Ledger 1) (xs : List Note) :=
  ∀ a, D.view.atKey 0 a = Dispatch.total xs a

def Accounted (b : Bin) (xs : List Note) :=
  ∃ t z : List Note, (t ++ z ++ b.queue.toList).Perm xs ∧
    Tracks b.top t ∧ Tracks b.bottom z ∧ Tracks b.pool b.queue.toList ∧
    (∀ e ∈ t, Upper P e) ∧ ∀ e ∈ z, Lower e

theorem start : Tracks (Ledger.zero 1) [] := by
  intro i
  simp [Chunks.view_zero,Dispatch.initial,Dispatch.total]

theorem track_new {D : Ledger 1} {xs : List Note} (h : Tracks D xs) (e : Note) :
    Tracks (Till.deposit D 0 e) (e::xs) := by
  intro i
  rw [Dispatch.read_one,h i]
  simp [Dispatch.total,add_comm]

theorem track_push {D : Ledger 1} {xs : Bids} (h : Tracks D xs.toList) (e : Note) :
    Tracks (Till.deposit D 0 e) (xs.push e).toList := by
  intro i
  rw [Dispatch.read_one,h i,Dispatch.total_push]

theorem account_add (b : Bin) (xs : List Note) (e : Note) (h : Accounted P b xs) :
    Accounted P (add P b e) (e::xs) := by
  obtain ⟨t,z,u,tt,tz,tq,f,g⟩ := h
  rw [add]
  split
  · next h =>
    have a : Lower e := by simpa [Lower] using h
    refine ⟨t,e::z,?_,tt,track_new tz e,tq,f,?_⟩
    · exact ((List.perm_middle.append_right b.queue.toList).trans (u.cons e))
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|k
      · exact a
      · exact g y k
  · split
    · next h =>
      have a : Upper P e := Bool.and_eq_true_iff.mp h
      refine ⟨e::t,z,u.cons e,track_new tt e,tz,tq,?_,g⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|k
      · exact a
      · exact f y k
    · refine ⟨t,z,?_,tt,tz,track_push tq e,f,g⟩
      change (t ++ z ++ (b.queue.push e).toList).Perm _
      rw [Array.toList_push,← List.append_assoc]
      exact List.perm_append_comm.trans (u.cons e)

theorem account_fold (xs ys : List Note) (b : Bin) (h : Accounted P b ys) :
    Accounted P (xs.foldl (add P) b) (xs ++ ys) := by
  induction xs generalizing b ys with
  | nil => exact h
  | cons e xs ih =>
    obtain ⟨t,z,u,q⟩ := ih _ _ (account_add P b ys e h)
    exact ⟨t,z,u.trans List.perm_middle,q⟩

theorem sorted (xs : Bids) : Accounted P (sort P xs) xs.toList := by
  have h : Accounted P empty [] :=
    ⟨[],[],List.Perm.refl _,start,start,start,by simp,by simp⟩
  simpa only [Array.foldl_toList,List.append_nil,sort] using
    account_fold P xs.toList [] empty h

end N18.Radial.Fast.Refine.Latitude.Streaming
