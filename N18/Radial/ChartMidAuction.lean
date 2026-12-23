import N18.Radial.ChartMidVoucher

namespace N18.Radial.Fast.Refine.Latitude.Auction

open Express Solve
open Chunks (Ledger deposit)

abbrev Bids := Array Asset
abbrev Live := Ledger 1 × Bids

def enter (D : Live) (e : Asset) : Live :=
  let m := deposit D.1 0 e.w e.a e.b
  let a := if e.m = 0 then D.2 else D.2.push e
  (m,a)

def move (P : PriceRows.Table 1) (D : Live) (e : Asset) : Live :=
  if Bracket.less P e.w e.a e.b 0 e.m then
    (deposit D.1 0 e.w e.a e.b,D.2)
  else (D.1,D.2.push e)

def release (xs : Bids) (v : Sheet 1) :=
  let t := xs.foldl (move (PriceRows.table v)) (Ledger.zero 1,#[])
  (t.1.view,t.2)

structure Offer where
  price : Sheet 1
  mass : Sheet 1
  waiting : Bids

def propose (M : Market) (z D A : Sheet 1) (xs : Bids) :
    Nat → Nat → Sheet 1 → Offer
  | 0,_,_ => ⟨A,D,xs⟩
  | k+1,last,B =>
    let h := Joint.mean A B
    let out := release xs h
    if out.2.size = xs.size then ⟨A,D,xs⟩ else
      let E := minus D out.1
      if out.2.size = last then ⟨h,E,out.2⟩ else
        propose M z D A xs k out.2.size (ask M z E)

def next (M : Market) (z D : Sheet 1) (xs : Bids) :=
  let A := ask M z D
  let out := release xs A
  if out.2.size < xs.size then Offer.mk A (minus D out.1) out.2 else
    propose M z D A xs 42 (xs.size+1) (Sheet.zero 1)

def rounds (M : Market) (z : Sheet 1) :
    Nat → Sheet 1 → Bids → List (Sheet 1) → List (Sheet 1)
  | 0,D,_,vs => ask M z D :: vs
  | fuel+1,D,xs,vs =>
    if xs.isEmpty then ask M z D :: vs else
      let q := next M z D xs
      if q.waiting.size = xs.size then q.price::vs else
        rounds M z fuel q.mass q.waiting (q.price::vs)

def guides (xs : List Asset) (R : Reserve) (M : Market) (fuel : Nat) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  let A := xs.foldl enter (Ledger.zero 1,#[])
  (rounds M z fuel A.1.view A.2 []).toArray

variable {r : Fin 13 → Nat} {c : Nat}

def run (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth fuel : Nat)
    (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  let xs := (Timber.collect Z H).reverse
  Bracket.settle xs (flatten (guides xs R M fuel)) R M

end N18.Radial.Fast.Refine.Latitude.Auction
