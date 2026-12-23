import N18.Radial.ChartFirstReset
import N18.Radial.ChartFirstPriceRows

namespace N18.Radial.Fast.Refine.Latitude

variable {r : Fin 13 → Nat} {c n : Nat}

/-- A tier only suggests where to book a point. The charge is checked
against the prices computed from the resulting deposits. -/
def tier (v : PriceRows.Table (n+1)) (w : Weights) (m : Int) : Fin (n+1) :=
  let top := Fin.last n
  let val := PriceRows.quote v w (PriceRows.row w.low) (PriceRows.row w.high)
  if val top ≤ m then top
  else if m = 0 then 0
  else (search val m 20 0 top).1

def post (v : PriceRows.Table (n+1)) : ByRule.Rule (n+1) :=
  fun B w m =>
    let k := tier v w m
    Dense.push B w ⟨k,k,w.weight⟩ m

def score (B : Book n) (R : Reserve) (M : Market) : Bool :=
  let v := B.prices R M 13500
  v.passes v && decide (PriceRows.debit B v = 0)

def runs (D : Board (fun i => r i+1) (c+1)) (dy : Cache 13 Word)
    (X : Signed (fun i => r i+1) (c+1)) (H : Cache 13 Word) (depth : Nat)
    (v : Sheet (n+1)) (R : Reserve) (M : Market) : Bool :=
  let Z : Test r c := ⟨D,X,dy,Word.zero,false,depth⟩
  score (Basal.collect Z H (post (PriceRows.table v))) R M

end N18.Radial.Fast.Refine.Latitude
