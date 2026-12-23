import N18.Radial.ChartMidDispatchScale

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Note Bids)
open Dispatch (Level)
open Tandem (Offer)
open Streaming (Bin)

def peel (price : Offer) (fuel : Nat) :
    List Tray → Sheet 1 → Bids → Bids → List Level → Array Level
  | [],D,xs,ys,vs => (Skip.rounds price 1 4 fuel 0 D (xs ++ ys) #[] vs).toArray
  | t::ts,D,xs,ys,vs =>
    let active := xs ++ t.bids
    if active.isEmpty then peel price fuel ts D active ys vs else
      let q := Dispatch.release active (price D)
      if q.taken.isEmpty then peel price fuel ts D active ys vs else
        let s := q.stock.view
        peel price fuel ts (Solve.minus D s) q.waiting ys (⟨s,q.taken⟩::vs)

@[noinline] def shift (price : Offer) (A : Bin) (fuel : Nat) (b : Baskets) :=
  let D := Streaming.sum A.pool.view A.bottom.view
  peel price fuel b.shelves.toList.reverse D #[] b.tail.bids [⟨A.top.view,#[]⟩]

end N18.Radial.Fast.Refine.Latitude.Scale
