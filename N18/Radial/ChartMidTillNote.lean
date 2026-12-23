import N18.Radial.ChartMidTill

namespace N18.Radial.Fast.Refine.Latitude.Till

open PriceRows (Block)
open Chunks (Ledger)

structure Note where
  w : Weights
  a : Block
  b : Block
  value : Int
  amount : Int
  valid : Bool
  limit : UInt64
  stocked : Bool
  ok : Good w a b
  hv : valid = (a.valid && b.valid && PackedCost.fits value)
  hl : limit = Limb.word value * 128
  hs : stocked = (decide (amount ≠ 0) && (a.valid && b.valid && PackedCost.fits amount))

def note (x : @& Corner) (w m : Int) : Note :=
  let v := x.a.valid && x.b.valid
  ⟨x.w,x.a,x.b,m,w,v && PackedCost.fits m,Limb.word m * 128,
    decide (w ≠ 0) && (v && PackedCost.fits w),x.ok,rfl,rfl,rfl⟩

def Note.view (e : Note) : Counter.Slip :=
  ⟨weight e.w e.a e.b,e.a,e.b,e.value,e.amount,e.valid,e.limit,e.ok.1,e.ok.2,e.hv,e.hl⟩

variable {n : Nat}

@[noinline] def exactCost (P : @& PriceRows.Table n) (s : @& Note) (k : Fin n) :=
  Tender.value P (weight s.w s.a s.b) s.a s.b k

def less (P : @& PriceRows.Table n) (s : @& Note) (k : Fin n) : Bool :=
  let t := P.blocks.get k
  let x := t.get s.w.first
  let y := t.get s.w.second
  let fallback := fun _ : Unit => decide (exactCost P s k ≤ s.value)
  if s.valid && x.valid && y.valid then
    Bracket.test (Bracket.add (Bracket.dot s.a x) (Bracket.dot s.b y)) s.limit fallback
  else fallback ()

def deposit (l : Ledger n) (k : Fin n) (s : @& Note) : Ledger n :=
  match l with
  | .plain p => Counter.deposit (.plain p) k s.view
  | .grid p =>
    if s.stocked then
      let m := Limb.word s.amount
      .grid (Counter.scatter (Counter.scatter p k s.w.first s.a m) k s.w.second s.b m)
    else Counter.deposit (.grid p) k s.view

end N18.Radial.Fast.Refine.Latitude.Till
