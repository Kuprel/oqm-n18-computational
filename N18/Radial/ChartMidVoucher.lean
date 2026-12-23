import N18.Radial.ChartMidBracket

namespace N18.Radial.Fast.Refine.Latitude.Bracket

open Express
open Chunks (Ledger Bills deposit)
variable {n : Nat}

def locate (P : @& PriceRows.Table n) (w : @& Weights) (a b : @& PriceRows.Block) (m : Int) :
    Nat → Fin n → Fin n → Fin n
  | 0,i,_ => i
  | fuel+1,i,j =>
    if j.val ≤ i.val + 1 then i else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      if less P w a b k m then locate P w a b m fuel k j else locate P w a b m fuel i k

def tier (P : @& PriceRows.Table (n+1)) (e : @& Asset) :=
  let top := Fin.last n
  if less P e.w e.a e.b top e.m then top
  else if e.m = 0 then 0
  else locate P e.w e.a e.b e.m 20 0 top

def issue (v : PriceRows.Table (n+1)) (S : Bills (n+1)) (e : Asset) : Bills (n+1) :=
  let k := tier v e
  (deposit S.1 k e.w e.a e.b,⟨e,k⟩::S.2)

def credit (xs : List Asset) (v : Sheet (n+1)) :=
  Chunks.Bills.view (xs.foldl (issue (PriceRows.table v)) (Ledger.zero _,[]))

def paid (v : PriceRows.Table n) (p : @& Allocation n) :=
  let e := p.item
  if e.w.weight = 0 then true else
    if 0 < e.w.weight then less v e.w e.a e.b p.level e.m
    else decide (e.m ≤ Tender.value v e.w e.a e.b p.level)

def check (xs : List (Allocation n)) (v : PriceRows.Table n) :=
  xs.all (paid v)

open Solve
variable {r : Fin 13 → Nat} {c : Nat}

def settle (xs : List Asset) (v : Sheet (n+1)) (R : Reserve) (M : Market) :=
  let S := credit xs v
  let pr := M.actual ⟨S.cash,R.spare,R.zero,0,0⟩ 13500
  let P := PriceRows.table pr
  pr.passes pr && check S.allocations P

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := (Timber.collect Z H).reverse
  settle xs (flatten (Tender.guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Bracket
