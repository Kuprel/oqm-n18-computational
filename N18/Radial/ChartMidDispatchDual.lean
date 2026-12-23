import N18.Radial.ChartMidDispatchTandemProof

namespace N18.Radial.Fast.Refine.Latitude.Tandem

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark Released stop_ok release_ok)
open Streaming (Tracks Slice Running at_end released reduce sum Bin)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open First.Rules
variable {r : Fin 13 → ℕ} {c : ℕ}

/-- A shared assignment proves both market inequalities. Each quote
is validated separately against the same occurrences and totals. -/
theorem pay_ok (xs : Bids) (q : Sheet 1) (R : Reserve) (M N : Market) (fuel : ℕ)
    (U : Market) (u : U = M ∨ U = N)
    (b : pay q (Streaming.sort (PriceRows.table q) xs) R M N fuel = true) :
    ∃ n, ∃ V : ByRule.Rule n, Pays V ∧
      score (Dispatch.applied V (Book.empty _) xs.toList) R U = true := by
  obtain ⟨t,z,p,a,w,pol,top,bot⟩ := Streaming.sorted (PriceRows.table q) xs
  let A := Streaming.sort (PriceRows.table q) xs
  let x := offer (Barter.prepare M) R M
  let y := offer (Barter.prepare N) R N
  have s := ticket_ok (dual x y) fuel A z pol w
  have paid : Streaming.settle (Barter.prepare U) q A.bottom.view R U
      (ticket (dual x y) fuel A) = true := by
    rcases u with rfl|rfl
    · exact (Bool.and_eq_true_iff.mp b).1
    · exact (Bool.and_eq_true_iff.mp b).2
  exact ⟨_,Streaming.certified_patch _ _ _ _ _ _ R U s p a w top bot paid⟩

theorem certified (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d m : ℕ) (hd : d ≤ m) (R : Reserve) (M N : Market) (fuel : ℕ) (q : Sheet 1)
    (U : Market) (u : U = M ∨ U = N)
    (h : pay q (Streaming.collect (PriceRows.table q) (Depot.board (r:=r) (c:=c) D)
      (Forest.prepare (r:=r) (c:=c) D dy m) ⟨D,X,dy,Word.zero,false,d⟩ H) R M N fuel = true) :
    Dispatch.ValidRule (r:=r) (c:=c) ⟨D,X,dy,Word.zero,false,d⟩ H R U := by
  rw [← Streaming.collect_eq] at h
  obtain ⟨n,V,p,t⟩ := pay_ok _ _ _ _ _ _ _ u h
  exact ⟨n,V,p,by rw [← Dispatch.rebuild _ _ V _
    (Dispatch.assets_eq (r:=r) (c:=c) D dy X H d m hd)]; exact t⟩

def payPlan (x : Streaming.Plan) (R : Reserve) (M N : Market) (f : ℕ) :=
  (pay x.threshold x.low R M N f || pay x.threshold x.high.get R M N f) ||
    (Streaming.payPlan x R M f && Streaming.payPlan x R N f)

theorem plan_ok (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d : ℕ) (R : Reserve) (M N : Market) (f : ℕ) (q : Sheet 1)
    (h : payPlan (Streaming.plan D (Depot.board (r:=r) (c:=c) D)
      (Forest.prepare (r:=r) (c:=c) D dy (d+2)) dy X H d q) R M N f = true)
    (U : Market) (u : U = M ∨ U = N) :
    ∃ k, Dispatch.ValidRule (r:=r) (c:=c) ⟨D,X,dy,Word.zero,false,k⟩ H R U := by
  simp only [payPlan,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with (a|a)|a
  · exact ⟨d,certified (r:=r) (c:=c) D dy X H d (d+2) (by omega) R M N f q U u a⟩
  · exact ⟨d+2,certified (r:=r) (c:=c) D dy X H (d+2) (d+2) le_rfl R M N f q U u a⟩
  · rcases u with rfl|rfl
    · exact Streaming.plan_ok (r:=r) (c:=c) D dy X H d R U f q a.1
    · exact Streaming.plan_ok (r:=r) (c:=c) D dy X H d R U f q a.2


end N18.Radial.Fast.Refine.Latitude.Tandem
