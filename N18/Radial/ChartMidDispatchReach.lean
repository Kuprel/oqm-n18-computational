import N18.Radial.ChartMidDispatchBorderIndependent

namespace N18.Radial.Fast.Refine.Latitude.Reach

open Till (Note Bids row square)
open Forest (Trees)
open Terrace (baseLine)
open Streaming (Bin empty)
open Dispatch (Level)

structure Limit where
  z : Int
  depth : Nat
deriving Repr

structure Rules where
  north : Limit
  south : Limit
  axial : Limit
  lateral : Limit
deriving Repr

def Rules.atPair (R : Rules) (g : Bool × Bool) : Limit :=
  if g.1 then (if g.2 then R.north else R.south)
  else (if g.2 then R.axial else R.lateral)

variable {r : Fin 13 → Nat} {c : Nat}

@[noinline] def collect (R : Rules) (P : PriceRows.Table 1) (T : Depot.Roots r c) (F : Trees r)
    (Z : Test r c) (H : Cache 13 Word) :=
  Fin.foldl 13 (fun B i =>
    let A := row T Z.signed i
    Fin.foldl (r i) (fun C j =>
      let W := Posting.spacing Z i j
      let d := Posting.ground H i W
      let shared := (F.get i).get j
      Fin.foldl c (fun D k =>
        allFour (fun E g =>
          let u := R.atPair g
          LocalSplit.cover u.z P (min u.depth Z.depth) shared
            (baseLine (g.1 && g.2) d) (square i A j k g) E) D) C) B) empty

@[noinline] def keyStats (xs : Bids) :=
  xs.foldl (fun (q : Array Nat) x => q.modify x.w.first.val (· + 1)) (Array.replicate 22 0)

@[noinline] def sizeStats (ls : Array Level) :=
  ls.map (fun t => t.bids.size)

@[noinline] def blockStats (ls : Array Level) :=
  ls.map fun t =>
    t.bids.foldl (fun (q : Array Nat) x =>
      q.modify (if x.w.first.val < 9 then 0 else if x.w.first.val < 16 then 1 else
        if x.w.first.val < 19 then 2 else 3) (· + 1)) (Array.replicate 4 0)

@[noinline] def trial (q : Sheet 1) (A : Bin) (R : Reserve) (M N : Market)
    (ratio : UInt64) (period fuel : Nat) :=
  let P := Barter.prepare M
  let Q := Barter.prepare N
  let ls := Skip.ticket (Tandem.dual (Tandem.offer P R M) (Tandem.offer Q R N)) ratio period fuel A
  Streaming.settle P q A.bottom.view R M ls && Streaming.settle Q q A.bottom.view R N ls

end N18.Radial.Fast.Refine.Latitude.Reach
