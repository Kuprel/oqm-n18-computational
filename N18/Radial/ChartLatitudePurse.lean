import N18.Radial.ChartMidBarter
import N18.Radial.ChartMidForest

namespace N18.Radial.Fast.Refine.Latitude.Purse

open Chunks (Ledger)
open Till (Note Bids Offer release enter paid)
open Solve (minus flatten)
open Barter (charge)

def propose (P : Barter.Rates) (z D A : Sheet 1) (xs : Bids) :
    Nat → Nat → Sheet 1 → Offer
  | 0,_,_ => ⟨A,D,xs⟩
  | k+1,last,B =>
    let h := Joint.mean A B
    let out := release xs h
    if out.2.size = xs.size then ⟨A,D,xs⟩ else
      let E := minus D out.1
      if out.2.size = last then ⟨h,E,out.2⟩ else
        propose P z D A xs k out.2.size (charge P z E)

def next (P : Barter.Rates) (z D : Sheet 1) (xs : Bids) :=
  let A := charge P z D
  let out := release xs A
  if out.2.size < xs.size then Offer.mk A (minus D out.1) out.2 else
    propose P z D A xs 42 (xs.size+1) (Sheet.zero 1)

def rounds (P : Barter.Rates) (z : Sheet 1) :
    Nat → Sheet 1 → Bids → List (Sheet 1) → List (Sheet 1)
  | 0,D,_,vs => charge P z D :: vs
  | fuel+1,D,xs,vs =>
    if xs.isEmpty then charge P z D :: vs else
      let q := next P z D xs
      if q.waiting.size = xs.size then q.price::vs else
        rounds P z fuel q.mass q.waiting (q.price::vs)

def guides (P : Barter.Rates) (xs : Array Note) (R : Reserve) (M : Market) (fuel : Nat) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  let A := xs.foldl enter (Ledger.zero 1,#[])
  (rounds P z fuel A.1.view A.2 []).toArray

variable {n : Nat}

def settle (t : Barter.Rates) (xs : Array Note) (v : Sheet (n+1)) (R : Reserve) (M : Market) :=
  let S := xs.foldl (Vault.issue (PriceRows.table v)) (Ledger.zero _,#[])
  let pr := Barter.actual t M ⟨S.1.view,R.spare,R.zero,0,0⟩ 13500
  let P := PriceRows.table pr
  pr.passes pr && S.2.all (paid P)

def pay (xs : Array Note) (R : Reserve) (M : Market) (fuel : Nat) :=
  let t := Barter.prepare M
  settle t xs (flatten (guides t xs R M fuel)) R M

variable {r : Fin 13 → Nat} {c : Nat}

def run (T : Depot.Roots r c) (F : Forest.Trees r) (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := Forest.collect T F Z H
  pay xs R M fuel

end N18.Radial.Fast.Refine.Latitude.Purse
