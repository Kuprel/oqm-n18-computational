import N18.Radial.ChartMidDispatchScaleAccepted

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)
open First.Rules

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Pilot where
  slots : ℕ
  rate : Sheet slots

def propose (price : Offer) (A : Bin) (fuel cut : ℕ) (prior : Option Pilot) :=
  match prior with
  | none => Skip.ticket price 1 4 fuel A
  | some u => shift price A fuel (gather u.rate cut A.queue)

def solve (q : Sheet 1) (R : Reserve) (M N : Market) (A : Bin)
    (fuel cut : ℕ) (extra : ℤ) (prior : Option Pilot) :=
  let P := Barter.prepare M
  let Q := Barter.prepare N
  let price := Tandem.dual (Tandem.offer P R M) (Tandem.offer Q R N)
  let ls := propose price A fuel cut prior
  if audit P Q R M N q A ls then some (Pilot.mk ls.size (guide price ls extra))
  else none

theorem checked (q : Sheet 1) (R : Reserve) (M N : Market) (xs : Bids)
    (fuel cut : ℕ) (extra : ℤ) (u : Option Pilot) (v : Pilot)
    (h : solve q R M N (Streaming.sort (PriceRows.table q) xs) fuel cut extra u = some v)
    {U : Market} (g : U = M ∨ U = N) :
    ∃ n, ∃ V : ByRule.Rule n, Pays V ∧
      score (Dispatch.applied V (Book.empty _) xs.toList) R U = true := by
  simp only [solve] at h
  split at h
  · next good =>
    cases u with
    | none => exact Reach.pay_ok xs q R M N fuel U g good
    | some a =>
      let price := Tandem.dual (Tandem.offer (Barter.prepare M) R M)
        (Tandem.offer (Barter.prepare N) R N)
      apply accepted_shift price xs q R U fuel a.rate cut
      rw [audit] at good
      rcases g with rfl|rfl
      · exact (Bool.and_eq_true_iff.mp good).1
      · exact (Bool.and_eq_true_iff.mp good).2
  · contradiction

end N18.Radial.Fast.Refine.Latitude.Scale
