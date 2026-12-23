import N18.Radial.ChartMidDispatchRough

namespace N18.Radial.Fast.Refine.Latitude.Tandem

open Dispatch (Cart Level release finish)
open Till (Bids)
open Solve (minus)
open Streaming (Bin combine)

abbrev Offer := Sheet 1 → Sheet 1

def propose (price : Offer) (D A : Sheet 1) (xs : Bids) :
    Nat → Nat → Sheet 1 → Cart
  | 0,_,_ => { Dispatch.empty with waiting := xs }
  | k+1,last,B =>
    let out := release xs (Joint.mean A B)
    if out.waiting.size = xs.size then { Dispatch.empty with waiting := xs } else
      if out.waiting.size = last then out else
        let E := minus D out.stock.view
        propose price D A xs k out.waiting.size (price E)

def next (price : Offer) (D : Sheet 1) (xs : Bids) :=
  let A := price D
  let out := release xs A
  if out.waiting.size < xs.size then out else
    propose price D A xs 42 (xs.size+1) (Sheet.zero 1)

def rounds (price : Offer) :
    Nat → Sheet 1 → Bids → List Level → List Level
  | 0,D,xs,vs => finish D #[] xs vs
  | fuel+1,D,xs,vs =>
    if xs.isEmpty then finish D #[] xs vs else
      let q := next price D xs
      if q.waiting.size = xs.size then finish D #[] xs vs else
        let s := q.stock.view
        rounds price fuel (minus D s) q.waiting (⟨s,q.taken⟩::vs)

def ticket (price : Offer) (fuel : Nat) (A : Bin) :=
  let D := Streaming.sum A.pool.view A.bottom.view
  (rounds price fuel D A.queue [⟨A.top.view,#[]⟩]).toArray

def offer (P : Barter.Rates) (R : Reserve) (M : Market) : Offer :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  Barter.charge P z

def dual (x y : Offer) : Offer := fun D => combine (x D) (y D)

@[noinline] def pay (q : Sheet 1) (A : Bin) (R : Reserve) (M N : Market) (fuel : Nat) :=
  let P := Barter.prepare M
  let Q := Barter.prepare N
  let marks := ticket (dual (offer P R M) (offer Q R N)) fuel A
  Streaming.settle P q A.bottom.view R M marks &&
    Streaming.settle Q q A.bottom.view R N marks

end N18.Radial.Fast.Refine.Latitude.Tandem
