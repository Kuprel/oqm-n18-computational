import N18.Radial.ChartMidDepot

namespace N18.Radial.Fast.Refine.Latitude.Counter

open PriceRows (Block)
open Chunks (Grid Ledger)

structure Slip where
  base : Weights
  a : Block
  b : Block
  value : Int
  amount : Int
  valid : Bool
  limit : UInt64
  ha : a = PriceRows.row base.low
  hb : b = PriceRows.row base.high
  hv : valid = (a.valid && b.valid && PackedCost.fits value)
  hl : limit = Limb.word value * 128

def ticket (x : Porch.Saved) (w m : Int) : Slip :=
  ⟨x.point.data,x.a,x.b,m,w,x.a.valid && x.b.valid && PackedCost.fits m,
    Limb.word m * 128,x.ha,x.hb,rfl,rfl⟩

def view (s : Slip) : Express.Asset :=
  ⟨{ s.base with weight := s.amount },s.value,s.a,s.b,s.ha,s.hb⟩

variable {n : Nat}

def less (P : @& PriceRows.Table n) (s : @& Slip) (k : Fin n) : Bool :=
  let t := P.blocks.get k
  let x := t.get s.base.first
  let y := t.get s.base.second
  let fallback := fun _ : Unit => decide (Tender.value P s.base s.a s.b k ≤ s.value)
  if s.valid && x.valid && y.valid then
    Bracket.test (Bracket.add (Bracket.dot s.a x) (Bracket.dot s.b y)) s.limit fallback
  else fallback ()

def scatter (p : Grid n) (k : Fin n) (j : Fin 22) (v : @& Block) (m : UInt64) : Grid n :=
  let i := k.val * 22 + j.val
  ⟨p.data.modify i (fun x => Chunks.bump x v m), by rw [Array.size_modify,p.size]⟩

def deposit (l : Ledger n) (k : Fin n) (s : @& Slip) : Ledger n :=
  match l with
  | .plain p => .plain (Posting.deposit p k (view s).w s.a s.b)
  | .grid p =>
    if s.amount = 0 then .grid p else
    if s.a.valid && s.b.valid && PackedCost.fits s.amount then
      let m := Limb.word s.amount
      .grid (scatter (scatter p k s.base.first s.a m) k s.base.second s.b m)
    else .plain (Dense.deposit p.expand k (view s).w s.amount)

end N18.Radial.Fast.Refine.Latitude.Counter
