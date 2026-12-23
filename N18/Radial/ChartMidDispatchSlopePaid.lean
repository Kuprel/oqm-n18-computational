import N18.Radial.ChartMidDispatchSlopeTicket
import N18.Radial.ChartMidDispatchDual

namespace N18.Radial.Fast.Refine.Latitude.LocalSplit

open Till (Note Bids Panel line branch row square)
open N18.Interpolation.LabelLaw.Ball.Chart
open Signal (neg)
open Dispatch (applied)
open Streaming (sort)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open First.Rules

def pay (q : Sheet 1) (A : Streaming.Bin) (R : Reserve) (M N : Market) (fuel : ℕ) :=
  let P := Barter.prepare M
  let Q := Barter.prepare N
  let ls := Skip.ticket (Tandem.dual (Tandem.offer P R M) (Tandem.offer Q R N)) 1 4 fuel A
  Streaming.settle P q A.bottom.view R M ls && Streaming.settle Q q A.bottom.view R N ls

open Tandem (offer dual)

variable {r : Fin 13 → ℕ} {c : ℕ}

def ValidRule (Z : Test r c) (H : Cache 13 Word) (R : Reserve) (M : Market) :=
  ∃ (z : ℤ) (n : ℕ), ∃ V : ByRule.Rule n, Pays V ∧ score (account z Z H V) R M = true

theorem pay_ok (xs : Bids) (q : Sheet 1) (R : Reserve) (M N : Market) (fuel : ℕ)
    (U : Market) (u : U = M ∨ U = N)
    (b : pay q (Streaming.sort (PriceRows.table q) xs) R M N fuel = true) :
    ∃ n, ∃ V : ByRule.Rule n, Pays V ∧
      score (Dispatch.applied V (Book.empty _) xs.toList) R U = true := by
  obtain ⟨t,z,p,a,w,pol,top,bot⟩ := Streaming.sorted (PriceRows.table q) xs
  let A := Streaming.sort (PriceRows.table q) xs
  let x := offer (Barter.prepare M) R M
  let y := offer (Barter.prepare N) R N
  have s := Skip.ticket_ok (dual x y) 1 4 fuel A z pol w
  have paid : Streaming.settle (Barter.prepare U) q A.bottom.view R U
      (Skip.ticket (dual x y) 1 4 fuel A) = true := by
    rcases u with rfl|rfl
    · exact (Bool.and_eq_true_iff.mp b).1
    · exact (Bool.and_eq_true_iff.mp b).2
  exact ⟨_,Streaming.certified_patch _ _ _ _ _ _ R U s p a w top bot paid⟩

theorem certified (z : ℤ) (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d m : ℕ) (hd : d ≤ m) (R : Reserve) (M N : Market) (fuel : ℕ) (q : Sheet 1)
    (U : Market) (u : U = M ∨ U = N)
    (h : pay q (collect z (PriceRows.table q) (Depot.board (r:=r) (c:=c) D)
      (Forest.prepare (r:=r) (c:=c) D dy m) ⟨D,X,dy,Word.zero,false,d⟩ H) R M N fuel = true) :
    ValidRule (r:=r) (c:=c) ⟨D,X,dy,Word.zero,false,d⟩ H R U := by
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,d⟩
  let T := Depot.board (r:=r) (c:=c) D
  have a := details_ok z (PriceRows.table q) T Z H m hd
  rw [← a] at h
  obtain ⟨n,V,p,t⟩ := pay_ok _ _ _ _ _ _ _ u h
  rw [record] at t
  exact ⟨z,n,V,p,t⟩

end N18.Radial.Fast.Refine.Latitude.LocalSplit
