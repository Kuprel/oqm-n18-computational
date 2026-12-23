import N18.Radial.ChartMidClerk

namespace N18.Radial.Fast.PriceRows.Clerk

open Refine.Latitude
open Chunks (Ledger)
variable {n : Nat}

structure Item (n : Nat) where
  cell : Cell
  m : Int
  part : Piece n
  fee : Int

def Item.view (p : Item n) : Payment n :=
  ⟨p.cell.z.w,p.m,p.part,p.fee⟩

structure Account (n : Nat) where
  cash : Ledger n
  spare : Int
  zero : Int
  errors : Int
  charges : List (Item n)

def blank (n : Nat) : Account n := ⟨Ledger.zero n,0,0,0,[]⟩
def Account.view (D : Account n) : Pending n :=
  ⟨D.cash.view,D.spare,D.zero,D.errors,D.charges.map Item.view⟩

def Account.totals (D : Account n) : Totals n :=
  ⟨D.cash.view,D.spare,D.zero,0,D.errors⟩

def deposit (p : Ledger n) (i : Fin n) (v : @& Cell) (m : Int) :=
  Chunks.deposit p i { v.z.w with weight := m } v.a v.b

def update (p : Ledger n) (v : @& Cell) (s : @& Piece n) :=
  let a := deposit p s.lo v s.amount
  deposit a s.hi v (v.z.w.weight-s.amount)

def enter (Q : @& Bid n) (P : @& Table (n+1)) (D : Account (n+1)) (v : @& Cell) (m : Int) :=
  let a := pay Q.rebate v.z.w
  let s := choose P v (m-a)
  Account.mk (update D.cash v s) (D.spare+v.z.spare) (D.zero+v.z.zero)
    (D.errors + if 0 ≤ m then 0 else 1) (⟨v,m,s,a⟩::D.charges)

def bill (P : @& Table n) (p : @& Item n) :=
  let v := p.cell
  let w := v.z.w
  let s := p.part
  let a := if s.amount == 0 then 0 else Tender.value P w v.a v.b s.lo * s.amount
  let b := if s.amount == w.weight then 0 else Tender.value P w v.a v.b s.hi * (w.weight-s.amount)
  max (p.m*w.weight) ((a+b)+p.fee*w.weight)

def due (D : Account n) (V : Sheet n) :=
  let P := table V
  D.charges.foldl (fun m p => m + bill P p) 0

end N18.Radial.Fast.PriceRows.Clerk
