import N18.Radial.ChartMidDispatchScaleShift

namespace N18.Radial.Fast.Refine.Latitude.Spur

open Till (Bids Note)
open Scale (Tray Baskets)
open Streaming (Bin)
open Dispatch (Level)
open Tandem (Offer)

abbrev Cap := Option (Sheet 1)

structure Plan where
  levels : Array Level
  caps : Array Cap

def peel (price : Offer) (fuel : Nat) :
    List Tray → Sheet 1 → Bids → Bids → List Level → List Cap → Plan
  | [],D,xs,ys,vs,ts =>
    let ls := Skip.rounds price 1 4 fuel 0 D (xs ++ ys) #[] vs
    ⟨ls.toArray,(List.replicate (ls.length - vs.length) none ++ ts).toArray⟩
  | t::bs,D,xs,ys,vs,ts =>
    let active := xs ++ t.bids
    if active.isEmpty then peel price fuel bs D active ys vs ts else
      let p := price D
      let q := Dispatch.release active p
      if q.taken.isEmpty then peel price fuel bs D active ys vs ts else
        let s := q.stock.view
        peel price fuel bs (Solve.minus D s) q.waiting ys (⟨s,q.taken⟩::vs) (some p::ts)

@[noinline] def shift (price : Offer) (A : Bin) (fuel : Nat) (b : Baskets) :=
  let D := Streaming.sum A.pool.view A.bottom.view
  peel price fuel b.shelves.toList.reverse D #[] b.tail.bids [⟨A.top.view,#[]⟩] [none]

def covered {n : Nat} (V : Sheet n) (k : Fin n) (p : Sheet 1) :=
  Streaming.allAxes.all (fun a => decide (V.atKey k a ≤ p.atKey 0 a))

def verified {n : Nat} (V : Sheet n) (k : Fin n) (w : Bids) : Cap → Bool
  | none => false
  | some p => covered V k p && w.all (fun x => x.stocked)

def paid (V : Sheet n) (P : PriceRows.Table n) (k : Fin n) (w : Bids) (c : Cap) :=
  verified V k w c || w.all (fun x => Till.paid P (x,k))

def settle (P : Barter.Rates) (q D : Sheet 1) (R : Reserve) (M : Market) (b : Plan) :=
  let pr := Dispatch.prices P R M b.levels
  let H := PriceRows.table pr
  pr.passes pr && Streaming.sufficient q D pr &&
    (List.finRange b.levels.size).all (fun k =>
      paid pr H k b.levels[k].bids (b.caps[k.val]?.getD none))

@[noinline] def audit (P Q : Barter.Rates) (R : Reserve) (M N : Market)
    (q : Sheet 1) (A : Bin) (b : Plan) :=
  settle P q A.bottom.view R M b && settle Q q A.bottom.view R N b

def stats (P : Barter.Rates) (R : Reserve) (M : Market) (b : Plan) :=
  let pr := Dispatch.prices P R M b.levels
  (List.finRange b.levels.size).foldl (fun z k =>
    let s := b.levels[k].bids.size
    match b.caps[k.val]?.getD none with
    | none => (z.1,z.2.1,z.2.2 + s)
    | some p => if covered pr k p then (z.1 + s,z.2.1,z.2.2) else (z.1,z.2.1+s,z.2.2)) ((0,0,0) : Nat × Nat × Nat)

end N18.Radial.Fast.Refine.Latitude.Spur
