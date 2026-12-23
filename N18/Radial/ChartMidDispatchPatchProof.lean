import N18.Radial.ChartMidDispatchPatchPayment

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open First.Rules

theorem certified_patch (vs : Array Level) (A : Bin) (xs t z : List Note)
    (q : Sheet 1) (R : Reserve) (M : Market)
    (s : Slice z A.queue vs.toList [⟨A.top.view,#[]⟩])
    (p : (t ++ z ++ A.queue.toList).Perm xs) (u : Tracks A.top t) (w : Tracks A.bottom z)
    (top : ∀ e ∈ t, Upper (PriceRows.table q) e)
    (bot : ∀ e ∈ z, Lower e)
    (b : settle (Barter.prepare M) q A.bottom.view R M vs = true) :
    ∃ V : ByRule.Rule vs.size, Pays V ∧
      score (Dispatch.applied V (Book.empty _) xs) R M = true := by
  have h : 0 < vs.size := Nat.lt_trans Nat.zero_lt_one (slice_size (A:=A) (vs:=vs) s)
  obtain ⟨zs,g,i⟩ := Dispatch.reorder _ _ (patch_perm (A:=A) (vs:=vs) s h p)
  obtain ⟨V,v,r⟩ := Dispatch.exists_rule zs ⟨0,h⟩
  rw [i] at r
  refine ⟨V,v,?_⟩
  rw [r]
  obtain ⟨a,f⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨pass,cert⟩ := Bool.and_eq_true_iff.mp a
  apply Dispatch.score_of_accepted _ _ R M _ pass
  · have tbl : (Dispatch.record zs).table = Dispatch.sheet vs := by
      apply Dispatch.sheet_ext
      intro k j
      rw [Dispatch.record,Dispatch.table_fold,← Dispatch.amount_perm g,
        patch_amount (A:=A) (vs:=vs) s h u]
      simp only [Book.empty,Dispatch.initial,zero_add]
    simp only [Book.prices,Book.balance,tbl,Dispatch.prices,Barter.actual_eq]
  · exact fun y hy => patch_paid (A:=A) (vs:=vs) h top bot w cert f y (g.mem_iff.mpr hy)

theorem pay_ok (xs : Bids) (q : Sheet 1) (R : Reserve) (M : Market) (fuel : ℕ)
    (b : pay q (sort (PriceRows.table q) xs) R M fuel = true) :
    ∃ n, ∃ V : ByRule.Rule n, Pays V ∧
      score (Dispatch.applied V (Book.empty _) xs.toList) R M = true := by
  obtain ⟨t,z,p,u,w,pol,top,bot⟩ := sorted (PriceRows.table q) xs
  let A := sort (PriceRows.table q) xs
  have s := ticket_ok (Barter.prepare M) R M fuel A z pol w
  exact ⟨_,certified_patch _ _ _ _ _ _ R M s p u w top bot b⟩



end N18.Radial.Fast.Refine.Latitude.Streaming
