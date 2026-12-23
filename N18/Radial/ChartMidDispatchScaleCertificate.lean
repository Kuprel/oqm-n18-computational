import N18.Radial.ChartMidDispatchScaleSolve

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Tracks Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000


open First.Rules

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem certified (z : Reach.Rules) (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d m : ℕ) (hd : d ≤ m) (R : Reserve) (M N : Market) (fuel : ℕ) (q : Sheet 1)
    (cut : ℕ) (extra : ℤ) (prior : Option Pilot) (v : Pilot)
    (U : Market) (u : U = M ∨ U = N)
    (h : solve q R M N (Reach.collect z (PriceRows.table q) (Depot.board (r:=r) (c:=c) D)
      (Forest.prepare (r:=r) (c:=c) D dy m) ⟨D,X,dy,Word.zero,false,d⟩ H) fuel cut extra prior = some v) :
    Reach.ValidRule (r:=r) (c:=c) ⟨D,X,dy,Word.zero,false,d⟩ H R U := by
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,d⟩
  let T := Depot.board (r:=r) (c:=c) D
  have a := Reach.details_ok z (PriceRows.table q) T Z H m hd
  rw [← a] at h
  obtain ⟨n,V,p,t⟩ := checked _ _ _ _ _ _ _ _ _ _ h u
  rw [Reach.record] at t
  exact ⟨z,n,V,p,t⟩

end N18.Radial.Fast.Refine.Latitude.Scale
