import N18.Radial.ChartMidChunk

namespace N18.Radial.Fast.Refine.Latitude.Chunks

open Express

inductive Ledger (n : Nat) where
  | grid (p : Grid n)
  | plain (p : Sheet n)

variable {n : Nat}

def Ledger.zero (n : Nat) : Ledger n := .grid (Grid.zero n)

def Ledger.view (l : Ledger n) : Sheet n :=
  match l with
  | .grid p => p.expand
  | .plain p => p

def deposit (l : Ledger n) (k : Fin n) (w : @& Weights) (a b : @& PriceRows.Block) :
    Ledger n :=
  match l with
  | .plain p => .plain (Posting.deposit p k w a b)
  | .grid p =>
    if w.weight = 0 then .grid p else
    if Desk.packed w a b then
      let m := Limb.word w.weight
      .grid ((p.scatter k w.first a m).scatter k w.second b m)
    else .plain (Dense.deposit p.expand k w w.weight)

abbrev Live := Ledger 1 × Solve.Active

def Live.view (l : Live) : Assets := ⟨l.1.view,l.2⟩

def enter (D : Live) (e : @& Asset) : Live :=
  let m := deposit D.1 0 e.w e.a e.b
  let a := if e.m = 0 then D.2 else D.2.push ⟨e.w,e.a,e.b,e.m⟩
  (m,a)

abbrev Bills (n : Nat) := Ledger n × List (Allocation n)

def Bills.view (s : Bills n) : Summary n := ⟨s.1.view,s.2⟩

def issue (v : PriceRows.Table (n+1)) (S : Bills (n+1)) (e : Asset) : Bills (n+1) :=
  let k := Posting.tier v e.w e.a e.b e.m
  (deposit S.1 k e.w e.a e.b,⟨e,k⟩::S.2)

def move (V : PriceRows.Table 1) (s : Live) (e : Solve.Bidder) : Live :=
  if PriceRows.quote V e.w e.a e.b 0 ≤ e.m then
    (deposit s.1 0 e.w e.a e.b,s.2)
  else (s.1,s.2.push e)

/-- Complete a single pass, expanding the six-slot ledger once. -/
def debit (xs : List Asset) :=
  Live.view (xs.foldl enter (Ledger.zero 1,#[]))

def credit (xs : List Asset) (v : Sheet (n+1)) :=
  Bills.view (xs.foldl (issue (PriceRows.table v)) (Ledger.zero _,[]))

def release (xs : Solve.Active) (v : Sheet 1) :=
  let a := xs.foldl (move (PriceRows.table v)) (Ledger.zero 1,#[])
  (a.1.view,a.2)

end N18.Radial.Fast.Refine.Latitude.Chunks
