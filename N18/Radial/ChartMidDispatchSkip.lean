import N18.Radial.ChartMidDispatchChords

namespace N18.Radial.Fast.Refine.Skip

open N18.Radial.Fast.Refine.Latitude
open Till (Note Bids)
open Dispatch (Cart Level)
open Tandem (Offer)
open Streaming (Bin)

structure Stage where
  active : Cart
  rest : Bids

def start : Stage := ⟨Dispatch.empty,#[]⟩

inductive Bucket where
  | take
  | wait
  | hold

/-- This estimate proposes a scheduling order only. Settlement still
checks every occurrence against the actual final prices. -/
def bucket (P : @& PriceRows.Table 1) (x : @& Note) (ratio : UInt64) : Bucket :=
  let t := P.blocks.get 0
  let a := t.get x.w.first
  let b := t.get x.w.second
  let exact := fun _ : Unit => if Till.less P x 0 then Bucket.take else Bucket.wait
  if x.valid && a.valid && b.valid then
    let c := Bracket.add (Bracket.dot x.a a) (Bracket.dot x.b b)
    if x.limit < c.main then
      if x.limit < c.main >>> ratio then .hold else .wait
    else if c.main + c.err ≤ x.limit then .take else exact ()
  else exact ()

def add (P : PriceRows.Table 1) (ratio : UInt64) (z : Stage) (e : Note) :=
  let a := z.active
  match bucket P e ratio with
  | .take => Stage.mk ⟨Till.deposit a.stock 0 e,a.waiting,a.taken.push e⟩ z.rest
  | .wait => Stage.mk ⟨a.stock,a.waiting.push e,a.taken⟩ z.rest
  | .hold => Stage.mk a (z.rest.push e)

@[noinline] def split (D : Sheet 1) (ratio : UInt64) (xs : Bids) :=
  xs.foldl (add (PriceRows.table D) ratio) start

def select (price : Offer) (D : Sheet 1) (ratio : UInt64) (age : Nat) (xs ys : Bids) :=
  let P := price D
  let q := if age = 0 then split P ratio (xs ++ ys)
    else Stage.mk (Dispatch.release xs P) ys
  if q.active.taken.isEmpty then
    Stage.mk (Tandem.next price D (xs ++ ys)) #[]
  else q

def rounds (price : Offer) (ratio : UInt64) (period : Nat) :
    Nat → Nat → Sheet 1 → Bids → Bids → List Level → List Level
  | 0,_,D,xs,ys,vs => Dispatch.finish D #[] (xs ++ ys) vs
  | fuel+1,age,D,xs,ys,vs =>
    if xs.isEmpty && ys.isEmpty then Dispatch.finish D #[] (xs ++ ys) vs else
      let q := select price D ratio age xs ys
      let a := q.active
      if a.taken.isEmpty then Dispatch.finish D #[] (xs ++ ys) vs else
        let s := a.stock.view
        let next := if q.rest.isEmpty then 0 else if age = 0 then period else age-1
        rounds price ratio period fuel next (Solve.minus D s) a.waiting q.rest (⟨s,a.taken⟩::vs)

@[noinline] def ticket (price : Offer) (ratio : UInt64) (period fuel : Nat) (A : Bin) :=
  let D := Streaming.sum A.pool.view A.bottom.view
  (rounds price ratio period fuel 0 D A.queue #[] [⟨A.top.view,#[]⟩]).toArray

end N18.Radial.Fast.Refine.Skip
