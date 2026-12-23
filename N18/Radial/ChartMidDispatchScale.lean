import N18.Radial.ChartMidDispatchReach

namespace N18.Radial.Fast.Refine.Latitude.Scale

open Till (Bids Note)
open Chunks (Ledger)
open Streaming (Bin)
open Dispatch (Level)
open Tandem (Offer)

structure Tray where
  mass : Ledger 1
  bids : Bids

def fresh : Tray := ⟨Ledger.zero 1,#[]⟩

@[inline] def push (t : Tray) (e : Note) : Tray :=
  ⟨Till.deposit t.mass 0 e,t.bids.push e⟩

structure Baskets where
  tail : Tray
  shelves : Array Tray

def fill (count : Nat) : Baskets := ⟨fresh,Array.replicate count fresh⟩

@[inline] def Baskets.put (b : Baskets) (i : Nat) (e : Note) :=
  if 0 < i ∧ i ≤ b.shelves.size then
    {b with shelves := b.shelves.modify (i-1) (push · e)}
  else {b with tail := push b.tail e}

variable {n : Nat}

@[inline] def rank (P : @& PriceRows.Table n) (cut : Nat) (e : @& Note) : Nat :=
  if h : cut < n then
    let l := Till.locate P e 32 ⟨cut,h⟩ ⟨n-1,by omega⟩
    l.val - cut
  else 0

@[noinline] def gather (p : Sheet n) (cut : Nat) (xs : Bids) :=
  let P := PriceRows.table p
  xs.foldl (fun b e => b.put (rank P cut e) e) (fill (n-cut-2))

def level (t : Tray) : Level := ⟨t.mass.view,t.bids⟩

@[noinline] def complete (price : Offer) (A : Bin) (fuel : Nat) (b : Baskets) :=
  let D := Streaming.sum b.tail.mass.view A.bottom.view
  let accepted := b.shelves.toList.map level ++ [⟨A.top.view,#[]⟩]
  (Skip.rounds price 1 4 fuel 0 D b.tail.bids #[] accepted).toArray

def guide (price : Offer) (vs : Array Level) (extra : Int) :=
  let D := (Dispatch.sheet vs).accumulate true
  let t := cache (n:=vs.size) fun k =>
    price (Sheet.tabulate fun _ a => D.atKey k a)
  Sheet.tabulate (n:=vs.size) fun k i =>
    let b := (t.get k).atKey 0 i
    let a := if h : 0 < k.val then (t.get ⟨k.val-1,by omega⟩).atKey 0 i else 0
    up ((100-extra)*a + (100+extra)*b) 200

@[noinline] def audit (P Q : Barter.Rates) (R : Reserve) (M N : Market)
    (q : Sheet 1) (A : Bin) (vs : Array Level) :=
  Streaming.settle P q A.bottom.view R M vs && Streaming.settle Q q A.bottom.view R N vs

end N18.Radial.Fast.Refine.Latitude.Scale
