import N18.Radial.ChartMidFunds

namespace N18.Radial.Fast.Refine.Latitude.Tender

open Express
open Chunks (Ledger Bills Live deposit)
variable {n : Nat}

/-- Borrow the price table and both blocks throughout the rank search. -/
@[inline] def dot (x y : @& PriceRows.Block) :=
  let u := quotient x.a y.a + (quotient x.b y.b + quotient x.c y.c)
  let v := quotient x.d y.d + (quotient x.e y.e + quotient x.f y.f)
  let p := PriceRows.rem x.a y.a + (PriceRows.rem x.b y.b + PriceRows.rem x.c y.c)
  let q := PriceRows.rem x.d y.d + (PriceRows.rem x.e y.e + PriceRows.rem x.f y.f)
  PackedCost.Terms.mk (u+v) (p+q) (x.valid && y.valid)

def value (P : @& PriceRows.Table n) (w : @& Weights) (u v : @& PriceRows.Block) (k : Fin n) :=
  let t := P.blocks.get k
  let z := PackedCost.merge (dot u (t.get w.first)) (dot v (t.get w.second))
  if z.ok then PackedCost.finish z else w.price P.raw k

def locate (P : @& PriceRows.Table n) (w : @& Weights) (a b : @& PriceRows.Block) (m : Int) :
    Nat → Fin n → Fin n → Fin n
  | 0,i,_ => i
  | fuel+1,i,j =>
    if j.val ≤ i.val + 1 then i else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      if value P w a b k ≤ m then locate P w a b m fuel k j else locate P w a b m fuel i k

def tier (P : @& PriceRows.Table (n+1)) (e : @& Asset) :=
  let top := Fin.last n
  if value P e.w e.a e.b top ≤ e.m then top
  else if e.m = 0 then 0
  else locate P e.w e.a e.b e.m 20 0 top

def issue (v : PriceRows.Table (n+1)) (S : Bills (n+1)) (e : Asset) : Bills (n+1) :=
  let k := tier v e
  (deposit S.1 k e.w e.a e.b,⟨e,k⟩::S.2)

def move (V : PriceRows.Table 1) (s : Live) (e : Solve.Bidder) : Live :=
  if value V e.w e.a e.b 0 ≤ e.m then
    (deposit s.1 0 e.w e.a e.b,s.2)
  else (s.1,s.2.push e)

def credit (xs : List Asset) (v : Sheet (n+1)) :=
  Chunks.Bills.view (xs.foldl (issue (PriceRows.table v)) (Ledger.zero _,[]))

def release (xs : Solve.Active) (v : Sheet 1) :=
  let a := xs.foldl (move (PriceRows.table v)) (Ledger.zero 1,#[])
  (a.1.view,a.2)

def paid (v : PriceRows.Table n) (p : @& Allocation n) :=
  let e := p.item
  if e.w.weight = 0 then true else
    let z := value v e.w e.a e.b p.level
    if 0 < e.w.weight then decide (z ≤ e.m) else decide (e.m ≤ z)

def check (xs : List (Allocation n)) (v : PriceRows.Table n) :=
  xs.all (paid v)

end N18.Radial.Fast.Refine.Latitude.Tender
