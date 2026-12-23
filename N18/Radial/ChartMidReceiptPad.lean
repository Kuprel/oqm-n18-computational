import N18.Radial.ChartMidCart

namespace N18.Radial.Fast.Refine.Latitude.Counter

open Chunks (Ledger)
variable {n : Nat}

abbrev Bills (n : Nat) := Ledger n × List (Slip × Fin n)

def locate (P : @& PriceRows.Table n) (e : @& Slip) :
    Nat → Fin n → Fin n → Fin n
  | 0,i,_ => i
  | fuel+1,i,j =>
    if j.val ≤ i.val + 1 then i else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      if less P e k then locate P e fuel k j else locate P e fuel i k

def tier (P : @& PriceRows.Table (n+1)) (e : @& Slip) :=
  let top := Fin.last n
  if less P e top then top
  else if e.value = 0 then 0
  else locate P e 20 0 top

def issue (v : PriceRows.Table (n+1)) (S : Bills (n+1)) (e : Slip) : Bills (n+1) :=
  let k := tier v e
  (deposit S.1 k e,(e,k)::S.2)

def paid (v : PriceRows.Table n) (p : @& (Slip × Fin n)) :=
  let e := p.1
  if e.amount = 0 then true else
    if 0 < e.amount then less v e p.2
    else decide (e.value ≤ Tender.value v e.base e.a e.b p.2)

def settle (xs : List Slip) (v : Sheet (n+1)) (R : Reserve) (M : Market) :=
  let S := xs.foldl (issue (PriceRows.table v)) (Ledger.zero _,[])
  let pr := M.actual ⟨S.1.view,R.spare,R.zero,0,0⟩ 13500
  let P := PriceRows.table pr
  pr.passes pr && S.2.all (paid P)

variable {r : Fin 13 → Nat} {c : Nat}

def run (T : Depot.Roots r c) (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := (collect T Z H).reverse
  settle xs (Solve.flatten (guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Counter
