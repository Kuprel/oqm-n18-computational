import N18.Radial.ChartMidDispatchSpurCertified

namespace N18.Radial.Fast.Refine.Latitude.Spur

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


theorem settle_eq (P : Barter.Rates) (q D : Sheet 1) (R : Reserve) (M : Market) (b : Plan)
    (h : Sound b) :
    settle P q D R M b = Streaming.settle P q D R M b.levels := by
  apply Bool.eq_iff_iff.mpr
  refine ⟨checked _ _ _ _ _ _ h,?_⟩
  intro v
  simp only [settle,Streaming.settle,Bool.and_eq_true] at v ⊢
  exact ⟨v.1,List.all_eq_true.mpr fun k hk =>
    Bool.or_eq_true_iff.mpr (Or.inr (List.all_eq_true.mp v.2 k hk))⟩

theorem audit_eq (P Q : Barter.Rates) (R : Reserve) (M N : Market) (q : Sheet 1)
    (A : Bin) (b : Plan) (h : Sound b) :
    audit P Q R M N q A b = Scale.audit P Q R M N q A b.levels := by
  rw [audit,Scale.audit,settle_eq _ _ _ _ _ _ h,settle_eq _ _ _ _ _ _ h]

open Scale (Pilot gather)

def solve (q : Sheet 1) (R : Reserve) (M N : Market) (A : Bin)
    (fuel cut : ℕ) (extra : ℤ) (prior : Option Pilot) :=
  match prior with
  | none => Scale.solve q R M N A fuel cut extra none
  | some u =>
    let P := Barter.prepare M
    let Q := Barter.prepare N
    let price := Tandem.dual (Tandem.offer P R M) (Tandem.offer Q R N)
    let b := shift price A fuel (gather u.rate cut A.queue)
    if audit P Q R M N q A b then some (Pilot.mk b.levels.size (Scale.guide price b.levels extra))
    else none

theorem solve_eq (q : Sheet 1) (R : Reserve) (M N : Market) (A : Bin)
    (fuel cut : ℕ) (extra : ℤ) (prior : Option Pilot) :
    solve q R M N A fuel cut extra prior = Scale.solve q R M N A fuel cut extra prior := by
  cases prior with
  | none => rfl
  | some u =>
    let P := Barter.prepare M
    let Q := Barter.prepare N
    let price := Tandem.dual (Tandem.offer P R M) (Tandem.offer Q R N)
    obtain ⟨a,h⟩ := shift_ok price A fuel (gather u.rate cut A.queue)
    simp only [solve,Scale.solve,Scale.propose]
    rw [audit_eq _ _ _ _ _ _ _ _ h,a]
    rfl

end N18.Radial.Fast.Refine.Latitude.Spur
