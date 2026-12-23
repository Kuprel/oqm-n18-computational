import N18.Radial.ChartMidDispatchScaleCertificate

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


abbrev Check := Option Pilot → ℕ → Option Pilot

def fallback (f : Check) (p : Option Pilot) (k : ℕ) :=
  match f p k with
  | some v => some v
  | none => f none k

def series (f : Check) : Option Pilot → List ℕ → Bool
  | _,[] => true
  | p,k::ks =>
    match fallback f p k with
    | none => false
    | some v => series f (some v) ks

theorem fallback_ok (f : Check) (p : Option Pilot) (k : ℕ) (u : Pilot)
    (h : fallback f p k = some u) : ∃ q, f q k = some u := by
  rw [fallback] at h
  split at h
  · next a => exact ⟨p,a.trans h⟩
  · exact ⟨none,h⟩

theorem included (f : Check) (p : Option Pilot) (ks : List ℕ)
    (h : series f p ks = true) (k : ℕ) (hk : k ∈ ks) :
    ∃ q u, f q k = some u := by
  induction ks generalizing p with
  | nil => simp at hk
  | cons i ks ih =>
    rw [series] at h
    split at h
    · contradiction
    · next v hv =>
      rcases List.mem_cons.mp hk with rfl|hw
      · obtain ⟨q,a⟩ := fallback_ok f p _ v hv
        exact ⟨q,v,a⟩
      exact ih _ h hw

end N18.Radial.Fast.Refine.Latitude.Scale
