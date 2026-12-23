import N18.Radial.ChartMidClerkCash
import N18.Radial.ChartMidClerkProof

namespace N18.Radial.Fast.PriceRows.Clerk

open Refine.Latitude
open Chunks (Ledger)
open N18.Interpolation.LabelLaw.Ball.Chart.First (dense_deposit)
variable {n : ℕ}

theorem blank_eq (n : ℕ) : (blank n).view = Pending.empty n := by
  simp only [blank,Account.view,Pending.empty,Chunks.view_zero,List.map_nil]

theorem deposit_eq (p : Ledger n) (i : Fin n) (v : Cell) (m : ℤ) :
    (deposit p i v m).view = p.view.deposit i v.z.w m := by
  let w := { v.z.w with weight := m }
  rw [deposit,Chunks.view_deposit,v.ha,v.hb]
  change Posting.deposit p.view i w (row w.low) (row w.high) = _
  rw [Posting.deposit_eq,dense_deposit]
  rfl

theorem update_eq (p : Ledger n) (v : Cell) (s : Piece n) :
    (update p v s).view = Direct.update p.view v.z.w v.a v.b s := by
  rw [update,deposit_eq,deposit_eq,v.ha,v.hb,Direct.update_eq,PackedCost.update_eq]
  rfl

theorem enter_eq (Q : Bid n) (D : Account (n+1)) (v : Cell) (m : ℤ) :
    (enter Q (table Q.prior) D v m).view = Direct.apply Q (table Q.prior) D.view v.z m := by
  simp only [enter,Account.view,Direct.apply,update_eq,choose_eq,pay_eq,List.map_cons,
    Item.view,v.ha,v.hb]

theorem bill_eq (P : Table n) (p : Item n) :
    bill P p = PriceRows.charge P p.view := by
  simp only [bill,PriceRows.charge,Item.view,PriceRows.numerator,Tender.value_eq,
    p.cell.ha,p.cell.hb]
  rfl

theorem due_eq (D : Account n) (V : Sheet n) :
    due D V = PriceRows.due D.view V := by
  simp only [due,PriceRows.due,Account.view,bill_eq,List.foldl_map]

end N18.Radial.Fast.PriceRows.Clerk
