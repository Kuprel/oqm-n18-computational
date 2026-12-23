import N18.Radial.ChartMidDispatchPatchProof
import N18.Radial.ChartMidDispatchMarket
import N18.Radial.ChartMidDispatchRough

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart
open Dispatch (Level Mark)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {r : Fin 13 → ℕ} {c : ℕ}

theorem certified (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d m : ℕ) (hd : d ≤ m) (R : Reserve) (M : Market) (fuel : ℕ) (q : Sheet 1)
    (h : pay q (collect (PriceRows.table q) (Depot.board (r:=r) (c:=c) D)
      (Forest.prepare (r:=r) (c:=c) D dy m) ⟨D,X,dy,Word.zero,false,d⟩ H) R M fuel = true) :
    Dispatch.ValidRule (r:=r) (c:=c) ⟨D,X,dy,Word.zero,false,d⟩ H R M := by
  rw [← collect_eq] at h
  obtain ⟨n,V,p,t⟩ := pay_ok _ _ _ _ _ h
  exact ⟨n,V,p,by rw [← Dispatch.rebuild _ _ V _
    (Dispatch.assets_eq (r:=r) (c:=c) D dy X H d m hd)]; exact t⟩

structure Plan where
  threshold : Sheet 1
  low : Bin
  high : Thunk Bin
  backup : Thunk Dispatch.Plan

def plan (D : Board (fun i => r i+1) (c+1)) (T : Depot.Roots r c)
    (F : Forest.Trees r) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (d : ℕ)
    (q : Sheet 1) : Plan :=
  let P := PriceRows.table q
  let data (k : ℕ) := collect P T F ⟨D,X,dy,Word.zero,false,k⟩ H
  ⟨q,data d,Thunk.mk fun _ => data (d+2),Thunk.mk fun _ => Dispatch.plan D T F dy X H d⟩

def payPlan (x : Plan) (R : Reserve) (M : Market) (f : ℕ) :=
  (pay x.threshold x.low R M f || pay x.threshold x.high.get R M f) ||
    Dispatch.payPlan x.backup.get R M f

theorem plan_ok (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d : ℕ) (R : Reserve) (M : Market) (f : ℕ) (q : Sheet 1)
    (h : payPlan (plan D (Depot.board (r:=r) (c:=c) D)
      (Forest.prepare (r:=r) (c:=c) D dy (d+2)) dy X H d q) R M f = true) :
    ∃ k, Dispatch.ValidRule (r:=r) (c:=c) ⟨D,X,dy,Word.zero,false,k⟩ H R M := by
  simp only [payPlan,Bool.or_eq_true] at h
  rcases h with (a|a)|a
  · exact ⟨d,certified (r:=r) (c:=c) D dy X H d (d+2) (by omega) R M f q a⟩
  · exact ⟨d+2,certified (r:=r) (c:=c) D dy X H (d+2) (d+2) le_rfl R M f q a⟩
  · exact Dispatch.plan_ok (r:=r) (c:=c) D dy X H d R M f a


end N18.Radial.Fast.Refine.Latitude.Streaming
