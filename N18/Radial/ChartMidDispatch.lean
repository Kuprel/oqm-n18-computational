import N18.Radial.ChartLatitudePurse

namespace N18.Radial.Fast.Refine.Latitude.Dispatch

open Chunks (Ledger)
open Till (Note Bids deposit less paid)
open Barter (charge)
open Solve (minus)

structure Cart where
  stock : Ledger 1
  waiting : Bids
  taken : Bids

def empty : Cart := ⟨Ledger.zero 1,#[],#[]⟩

def enter (D : Cart) (e : Note) :=
  let s := deposit D.stock 0 e
  if e.value = 0 then Cart.mk s D.waiting (D.taken.push e)
  else Cart.mk s (D.waiting.push e) D.taken

def move (P : PriceRows.Table 1) (D : Cart) (e : Note) :=
  if less P e 0 then Cart.mk (deposit D.stock 0 e) D.waiting (D.taken.push e)
  else Cart.mk D.stock (D.waiting.push e) D.taken

def release (xs : Bids) (h : Sheet 1) :=
  xs.foldl (move (PriceRows.table h)) empty

def propose (P : Barter.Rates) (z D A : Sheet 1) (xs : Bids) :
    Nat → Nat → Sheet 1 → Cart
  | 0,_,_ => { empty with waiting := xs }
  | k+1,last,B =>
    let out := release xs (Joint.mean A B)
    if out.waiting.size = xs.size then { empty with waiting := xs } else
      if out.waiting.size = last then out else
        let E := minus D out.stock.view
        propose P z D A xs k out.waiting.size (charge P z E)

def next (P : Barter.Rates) (z D : Sheet 1) (xs : Bids) :=
  let A := charge P z D
  let out := release xs A
  if out.waiting.size < xs.size then out else
    propose P z D A xs 42 (xs.size+1) (Sheet.zero 1)

structure Level where
  mass : Sheet 1
  bids : Bids

def finish (D : Sheet 1) (ys xs : Bids) (vs : List Level) :=
  Level.mk D (ys ++ xs) :: vs

def rounds (P : Barter.Rates) (z : Sheet 1) (ys : Bids) :
    Nat → Sheet 1 → Bids → List Level → List Level
  | 0,D,xs,vs => finish D ys xs vs
  | fuel+1,D,xs,vs =>
    if xs.isEmpty then finish D ys xs vs else
      let q := next P z D xs
      if q.waiting.size = xs.size then finish D ys xs vs else
        let s := q.stock.view
        rounds P z ys fuel (minus D s) q.waiting (⟨s,q.taken⟩::vs)

@[noinline] def prepare (xs : Bids) := xs.foldl enter empty

def ticket (P : Barter.Rates) (R : Reserve) (M : Market) (fuel : Nat) (A : Cart) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  (rounds P z A.taken fuel A.stock.view A.waiting []).toArray

def sheet (vs : Array Level) : Sheet vs.size :=
  Sheet.tabulate fun k i => vs[k].mass.atKey 0 i

def prices (P : Barter.Rates) (R : Reserve) (M : Market) (vs : Array Level) :=
  Barter.actual P M ⟨sheet vs,R.spare,R.zero,0,0⟩ 13500

def settle (P : Barter.Rates) (R : Reserve) (M : Market) (vs : Array Level) :=
  let pr := prices P R M vs
  let H := PriceRows.table pr
  pr.passes pr && (List.finRange vs.size).all (fun k => vs[k].bids.all (fun x => paid H (x,k)))

@[noinline] def pay (A : Cart) (R : Reserve) (M : Market) (fuel : Nat) :=
  let P := Barter.prepare M
  settle P R M (ticket P R M fuel A)

end N18.Radial.Fast.Refine.Latitude.Dispatch
