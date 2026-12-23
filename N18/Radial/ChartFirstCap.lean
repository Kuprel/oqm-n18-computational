import N18.Radial.ChartFirstByRule

namespace N18.Radial.Fast.Refine


namespace Cap

/-- Search prices only. Correctness will hold for any nonnegative multiplier. -/
def order (w k : Axis → Int) :=
  let axes := (List.finRange 22).flatMap fun i => [true,false].flatMap fun b =>
    (List.finRange 3).map fun j => ((i,b,j) : Axis)
  let slopes := (axes.filter fun j => 0 < w j).map fun j =>
    (up (k j * 2199023255552) (w j), j)
  slopes.mergeSort fun x y => decide (y.1 ≤ x.1)

def crossing (w u : Axis → Int) : List (Int × Axis) → Int → Int
  | [], _ => 0
  | (a,j)::rest, β =>
    let m := up (w j * u j) 2199023255552
    if β ≤ m then a else crossing w u rest (β - m)

def dual (w k u : Axis → Int) (β : Int) :=
  max 0 (crossing w u (order w k) β)

def quote (w k u : Axis → Int) (β : Int) :=
  let a := dual w k u β
  up (a*β) scale57 +
  up (Market.sumRow fun j =>
    max 0 (k j - (a*w j)/2199023255552) * max 0 (u j)) scale57

variable {n : Nat}

def prices (B : Book n) (R : Reserve) (M : Market) (W : Sheet 1) (q : Nat) : Sheet n :=
  let β := up (q*scale57) 1000000 + R.spare
  let left := B.table.accumulate false
  let right := B.table.accumulate true
  let w := W.atKey 0
  Sheet.tabulate fun k i =>
    up (quote w (M.key i) (right.atKey k) β + quote w (M.key i) (left.atKey k) β) 2

variable {r : Fin 13 → Nat} {k : Nat}

def score (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (M : Market) (W : Sheet 1) (X : Signed (fun i => r i+1) (k+1)) (pay : ByRule.Rule n)
    (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let Z : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  let B := ByRule.collect Z pay
  let V := prices B U M W q
  V.passes V && fits (B.entries.foldl (fun z a => z + Dense.cost V a) 0)

def atPoint (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  score D U dy M W (signedData noLoss D I c t J) (Quick.assign (Quick.guide P))
    extra depth q gamma fits

end Cap

end N18.Radial.Fast.Refine
