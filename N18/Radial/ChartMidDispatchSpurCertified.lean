import N18.Radial.ChartMidDispatchSpurPlan

namespace N18.Radial.Fast.Refine.Latitude.Spur

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


theorem paid_ok {n : ℕ} (V : Sheet n) (k : Fin n) (v : Level) (c : Cap)
    (t : Tagged v c) (h : paid V (PriceRows.table V) k v.bids c = true) :
    v.bids.all (fun x => Till.paid (PriceRows.table V) (x,k)) = true := by
  rcases Bool.or_eq_true_iff.mp h with a|a
  · cases c with
    | none => contradiction
    | some p =>
      obtain ⟨q,w⟩ := Bool.and_eq_true_iff.mp a
      have e (i : Axis) := of_decide_eq_true (List.all_eq_true.mp q i (Streaming.member i))
      apply Array.all_eq_true.mpr
      intro x hx
      exact Streaming.upper_paid p V k e
        ⟨Array.all_eq_true.mp w x hx,t v.bids[x] (by simp [Array.getElem_mem])⟩
  · exact a

theorem checked (P : Barter.Rates) (q D : Sheet 1) (R : Reserve) (M : Market) (b : Plan)
    (h : Sound b) (s : settle P q D R M b = true) :
    Streaming.settle P q D R M b.levels = true := by
  simp only [settle,Streaming.settle,Bool.and_eq_true] at s ⊢
  exact ⟨s.1,List.all_eq_true.mpr fun k hk =>
    paid_ok _ _ _ _ (tag b h k) (List.all_eq_true.mp s.2 k hk)⟩

theorem audit_ok (P Q : Barter.Rates) (R : Reserve) (M N : Market) (q : Sheet 1)
    (A : Bin) (b : Plan) (h : Sound b) (s : audit P Q R M N q A b = true) :
    Scale.audit P Q R M N q A b.levels = true := by
  exact Bool.and_eq_true_iff.mpr ⟨checked _ _ _ _ _ _ h (Bool.and_eq_true_iff.mp s).1,
    checked _ _ _ _ _ _ h (Bool.and_eq_true_iff.mp s).2⟩

end N18.Radial.Fast.Refine.Latitude.Spur
