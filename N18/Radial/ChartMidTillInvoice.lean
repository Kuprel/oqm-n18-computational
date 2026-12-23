import N18.Radial.ChartMidTillCart

namespace N18.Radial.Fast.Refine.Latitude.Till

open Chunks (Ledger)
variable {n : Nat}

abbrev Bills (n : Nat) := Ledger n × List (Note × Fin n)

def locate (P : @& PriceRows.Table n) (e : @& Note) :
    Nat → Fin n → Fin n → Fin n
  | 0,i,_ => i
  | fuel+1,i,j =>
    if j.val ≤ i.val + 1 then i else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      if less P e k then locate P e fuel k j else locate P e fuel i k

def tier (P : @& PriceRows.Table (n+1)) (e : @& Note) :=
  let top := Fin.last n
  if less P e top then top
  else if e.value = 0 then 0
  else locate P e 20 0 top

def issue (v : PriceRows.Table (n+1)) (S : Bills (n+1)) (e : Note) : Bills (n+1) :=
  let k := tier v e
  (deposit S.1 k e,(e,k)::S.2)

def paid (v : PriceRows.Table n) (p : @& (Note × Fin n)) :=
  let e := p.1
  if e.amount = 0 then true else
    if 0 < e.amount then less v e p.2
    else decide (e.value ≤ exactCost v e p.2)

def settle (xs : List Note) (v : Sheet (n+1)) (R : Reserve) (M : Market) :=
  let S := xs.foldl (issue (PriceRows.table v)) (Ledger.zero _,[])
  let pr := M.actual ⟨S.1.view,R.spare,R.zero,0,0⟩ 13500
  let P := PriceRows.table pr
  pr.passes pr && S.2.all (paid P)

end N18.Radial.Fast.Refine.Latitude.Till
