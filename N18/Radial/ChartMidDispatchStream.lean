import N18.Radial.ChartMidDispatch

namespace N18.Radial.Fast.Refine.Latitude.Streaming

open Till (Bids Note less deposit)
open Chunks (Ledger)
open Dispatch (Level)

structure Bin where
  top : Ledger 1
  bottom : Ledger 1
  pool : Ledger 1
  queue : Bids

def empty : Bin := ⟨Ledger.zero 1,Ledger.zero 1,Ledger.zero 1,#[]⟩

def add (P : PriceRows.Table 1) (z : Bin) (x : Note) : Bin :=
  if x.stocked && x.value == 0 then
    ⟨z.top,deposit z.bottom 0 x,z.pool,z.queue⟩
  else if x.stocked && less P x 0 then
    ⟨deposit z.top 0 x,z.bottom,z.pool,z.queue⟩
  else
    ⟨z.top,z.bottom,deposit z.pool 0 x,z.queue.push x⟩

def sum (x y : Sheet 1) : Sheet 1 :=
  Sheet.tabulate fun _ i => x.atKey 0 i + y.atKey 0 i

def starter (D : Sheet 1) (R : Reserve) (M : Market) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  Barter.charge (Barter.prepare M) z D

def combine (x y : Sheet 1) : Sheet 1 :=
  Sheet.tabulate fun _ i => max (x.atKey 0 i) (y.atKey 0 i)

def ticket (P : Barter.Rates) (R : Reserve) (M : Market) (fuel : Nat) (A : Bin) :=
  let z := M.levels (up (13500*scale57) 1000000 + R.spare) R.zero
  let D := sum A.pool.view A.bottom.view
  (Dispatch.rounds P z #[] fuel D A.queue [⟨A.top.view,#[]⟩]).toArray

def allAxes : List Axis :=
  (List.finRange 22).flatMap fun i => [true,false].flatMap fun b =>
    (List.finRange 3).map fun j => (i,b,j)

def sufficient (q D : Sheet 1) {n : Nat} (t : Sheet n) :=
  if h : 0 < n then
    let u : Fin n := ⟨n-1,by omega⟩
    let v : Fin n := ⟨0,h⟩
    allAxes.all (fun i =>
      decide (t.atKey u i ≤ q.atKey 0 i ∧ (D.atKey 0 i = 0 ∨ t.atKey v i = 0)))
  else false

def settle (P : Barter.Rates) (q D : Sheet 1) (R : Reserve) (M : Market) (vs : Array Level) :=
  let pr := Dispatch.prices P R M vs
  let H := PriceRows.table pr
  pr.passes pr && sufficient q D pr &&
    (List.finRange vs.size).all (fun k => vs[k].bids.all (fun x => Till.paid H (x,k)))

@[noinline] def pay (q : Sheet 1) (A : Bin) (R : Reserve) (M : Market) (fuel : Nat) :=
  let P := Barter.prepare M
  settle P q A.bottom.view R M (ticket P R M fuel A)

end N18.Radial.Fast.Refine.Latitude.Streaming
