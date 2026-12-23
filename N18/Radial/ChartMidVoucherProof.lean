import N18.Radial.ChartMidVoucher
import N18.Radial.ChartMidBracketCost

namespace N18.Radial.Fast.Refine.Latitude.Bracket

open Express
variable {n : ℕ}

theorem locate_eq (V : Sheet n) (w : Weights) (m : ℤ) (fuel : ℕ) (i j : Fin n) :
    locate (PriceRows.table V) w (PriceRows.row w.low) (PriceRows.row w.high) m fuel i j =
    Tender.locate (PriceRows.table V) w (PriceRows.row w.low) (PriceRows.row w.high) m fuel i j := by
  induction fuel generalizing i j with
  | zero => rfl
  | succ n ih =>
    rw [locate,Tender.locate]
    simp only [less_ok,decide_eq_true_eq,ih]

theorem tier_eq (V : Sheet (n+1)) (e : Asset) :
    tier (PriceRows.table V) e = Tender.tier (PriceRows.table V) e := by
  simp only [tier,Tender.tier,e.ha,e.hb,less_ok,decide_eq_true_eq,locate_eq]

theorem issue_eq (V : Sheet (n+1)) :
    issue (PriceRows.table V) = Tender.issue (PriceRows.table V) := by
  funext a e
  simp only [issue,Tender.issue,tier_eq]

theorem credit_eq (xs : List Asset) (V : Sheet (n+1)) : credit xs V = Tender.credit xs V := by
  simp only [credit,Tender.credit,issue_eq]

theorem paid_eq (V : Sheet n) : paid (PriceRows.table V) = Tender.paid (PriceRows.table V) := by
  funext p
  simp only [paid,Tender.paid,p.item.ha,p.item.hb,less_ok]

theorem settle_eq (xs : List Asset) (V : Sheet (n+1)) (R : Reserve) (M : Market) :
    settle xs V R M = Tender.settle xs V R M := by
  simp only [settle,Tender.settle,credit_eq,check,Tender.check,paid_eq]

theorem run_eq {r : Fin 13 → ℕ} {c : ℕ} :
    run (r:=r) (c:=c) = Joint.run := by
  rw [← Timber.run_eq]
  funext D dy X H depth fuel R M
  simp only [run,Timber.run,settle_eq]

end N18.Radial.Fast.Refine.Latitude.Bracket
