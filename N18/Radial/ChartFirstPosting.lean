import N18.Radial.ChartLatitudeTier

namespace N18.Radial.Fast.Refine.Latitude.Posting

variable {r : Fin 13 → Nat} {c n : Nat}

@[inline] def product (m x : UInt64) : Int :=
  PackedCost.finish ⟨quotient m x,PriceRows.rem m x,true⟩

def scatter (P : Sheet n) (k : Fin n) (j : Fin 22) (v : PriceRows.Block) (m : UInt64) :=
  let a := Dense.increment P k j 0 (product m v.a)
  let b := Dense.increment a k j 1 (product m v.b)
  let c := Dense.increment b k j 2 (product m v.c)
  let d := Dense.increment c k j 3 (product m v.d)
  let e := Dense.increment d k j 4 (product m v.e)
  Dense.increment e k j 5 (product m v.f)

def deposit (P : Sheet n) (k : Fin n) (w : Weights) (a b : PriceRows.Block) :=
  if w.weight = 0 then P else
  if a.valid && b.valid && PackedCost.fits w.weight then
    let m := Limb.word w.weight
    let Q := scatter P k w.first a m
    scatter Q k w.second b m
  else Dense.deposit P k w w.weight

def tier (v : PriceRows.Table (n+1)) (w : Weights) (a b : PriceRows.Block)
    (m : Int) : Fin (n+1) :=
  let top := Fin.last n
  let val := PriceRows.quote v w a b
  if val top ≤ m then top
  else if m = 0 then 0
  else (search val m 20 0 top).1

/-- Rank search and deposit use the same packed pair of six-slot vectors. -/
def post (v : PriceRows.Table (n+1)) : ByRule.Rule (n+1) :=
  fun B w m =>
    let a := PriceRows.row w.low
    let b := PriceRows.row w.high
    let k := tier v w a b m
    let s := Piece.mk k k w.weight
    Book.mk (deposit B.table k w a b) (⟨w,s,m*w.weight⟩::B.entries)

def runs (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth : Nat)
    (v : Sheet (n+1)) (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  score (Basal.collect Z H (post (PriceRows.table v))) R M

end N18.Radial.Fast.Refine.Latitude.Posting
