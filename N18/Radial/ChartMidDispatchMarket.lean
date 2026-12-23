import N18.Radial.ChartMidDispatchProof
import N18.Radial.ChartLatitudeTrellis

namespace N18.Radial.Fast.Refine.Latitude.Dispatch

open Till (Note Bids)
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

open N18.Interpolation.LabelLaw.Ball.Chart.Latitude (post_pays)

variable {r : Fin 13 → ℕ} {c : ℕ}

structure Plan where
  low : Bids
  high : Thunk Bids
  start : Cart
  backup : Thunk Cart

/-- Keep the starting balances and the optional finer subdivision
shared across both markets of a rectangle. -/
def plan (D : Board (fun i => r i+1) (c+1)) (T : Depot.Roots r c)
    (F : Forest.Trees r) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (d : ℕ) : Plan :=
  let data (k : ℕ) := Glen.collect T F ⟨D,X,dy,Word.zero,false,k⟩ H
  let xs := data d
  let ys := Thunk.mk fun _ => data (d+2)
  ⟨xs,ys,prepare xs,Thunk.mk fun _ => prepare ys.get⟩

def payPlan (x : Plan) (R : Reserve) (M : Market) (f : ℕ) :=
  (pay x.start R M f || pay x.backup.get R M f) ||
    (Purse.pay x.low R M f || Purse.pay x.high.get R M f)

theorem alternative (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d m : ℕ) (hd : d ≤ m) (R : Reserve) (M : Market) (fuel : ℕ)
    (h : Purse.pay (Glen.collect (Depot.board (r:=r) (c:=c) D)
      (Forest.prepare (r:=r) (c:=c) D dy m) ⟨D,X,dy,Word.zero,false,d⟩ H) R M fuel = true) :
    ValidRule (r:=r) (c:=c) ⟨D,X,dy,Word.zero,false,d⟩ H R M := by
  let xs := Glen.collect (Depot.board (r:=r) (c:=c) D)
    (Forest.prepare (r:=r) (c:=c) D dy m) ⟨D,X,dy,Word.zero,false,d⟩ H
  let v := Solve.flatten (Purse.guides (Barter.prepare M) xs R M fuel)
  have j := (Purse.checked (r:=r) (c:=c) D dy X H d m hd v R M).symm.trans h
  exact ⟨_,_,post_pays (PriceRows.table v),j⟩

theorem plan_ok (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word)
    (d : ℕ) (R : Reserve) (M : Market) (f : ℕ)
    (h : payPlan (plan D (Depot.board (r:=r) (c:=c) D)
      (Forest.prepare (r:=r) (c:=c) D dy (d+2)) dy X H d) R M f = true) :
    ∃ k, ValidRule (r:=r) (c:=c) ⟨D,X,dy,Word.zero,false,k⟩ H R M := by
  simp only [payPlan,Bool.or_eq_true] at h
  rcases h with (a|a)|(a|a)
  · exact ⟨d,certified (r:=r) (c:=c) D dy X H d (d+2) (by omega) R M f a⟩
  · exact ⟨d+2,certified (r:=r) (c:=c) D dy X H (d+2) (d+2) le_rfl R M f a⟩
  · exact ⟨d,alternative (r:=r) (c:=c) D dy X H d (d+2) (by omega) R M f a⟩
  · exact ⟨d+2,alternative (r:=r) (c:=c) D dy X H (d+2) (d+2) le_rfl R M f a⟩

end N18.Radial.Fast.Refine.Latitude.Dispatch
