import N18.Radial.ChartMidDispatchIsleOrder

namespace N18.Radial.Fast.Refine.Latitude.Isle

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open Streaming (Accounted)
open Scale (Pilot)
open First.Rules

theorem proposed (price : Offer) (A : Bin) (fuel cut : ℕ) (prior : Option Pilot)
    (zs : List Note) (z : Tracks A.bottom zs) (p : Tracks A.pool A.queue.toList) :
    Streaming.Slice zs A.queue (Scale.propose price A fuel cut prior).toList
      [⟨A.top.view,#[]⟩] := by
  cases prior with
  | none => exact Skip.ticket_ok price 1 4 fuel A zs p z
  | some a => exact Scale.shift_ok _ _ _ _ _ z (Scale.gather_ok _ _ _) p

theorem sold (q : Sheet 1) (R : Reserve) (M N : Market) (A : Bin) (xs : Bids)
    (fuel cut : ℕ) (extra : ℤ) (u : Option Pilot) (v : Pilot)
    (h : Spur.solve q R M N A fuel cut extra u = some v)
    (x : Accounted (PriceRows.table q) A xs.toList)
    {U : Market} (g : U = M ∨ U = N) :
    ∃ n, ∃ V : ByRule.Rule n, Pays V ∧
      score (Dispatch.applied V (Book.empty _) xs.toList) R U = true := by
  obtain ⟨t,z,a,b,w,tr,top,bot⟩ := x
  rw [Spur.solve_eq] at h
  simp only [Scale.solve] at h
  split at h
  · next good =>
    let price := Tandem.dual (Tandem.offer (Barter.prepare M) R M)
      (Tandem.offer (Barter.prepare N) R N)
    let q' := Scale.propose price A fuel cut u
    have s := proposed price A fuel cut u z w tr
    have r : Streaming.settle (Barter.prepare U) q A.bottom.view R U q' = true := by
      rw [Scale.audit] at good
      rcases g with rfl|rfl
      · exact (Bool.and_eq_true_iff.mp good).1
      · exact (Bool.and_eq_true_iff.mp good).2
    exact ⟨_,Streaming.certified_patch _ _ _ _ _ _ R U s a b w top bot r⟩
  · contradiction

end N18.Radial.Fast.Refine.Latitude.Isle
