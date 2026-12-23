import N18.Radial.ChartFirstScore

namespace N18.Radial.Fast.Refine


namespace Predict
variable {n : Nat}

/-- The rank-search prior uses a smaller scale so the common case fits
in a machine integer. All final charges still use the full-precision prices. -/
def quote (P : Sheet n) (w : Weights) (k : Fin n) :=
  let low := fold6 fun i => w.low i * P.atKey k (w.first,i)
  let high := fold6 fun i => w.high i * P.atKey k (w.second,i)
  up (low+high) 1048576

def assign (P : Sheet (n+1)) (B : Book (n+1)) (w : Weights) (m : Int) :=
  B.push w (choose (quote P w) m w.weight) m

def settle (P : Sheet (n+1)) (W : Spacing) (q : Quad) (B : Book (n+1)) :=
  let w := save2 W.weight
  let signs := q.signs
  let step (D : Book (n+1)) (u v : Bool) :=
    let a := q.corner u v
    assign P D (a.weight (w.get u)) (a.charge signs)
  step (step (step (step B false false) false true) true false) true true

def process (extra : Bool) (P : Sheet (n+1)) :
    Nat → Spacing → Quad → Book (n+1) → Book (n+1)
  | 0,W,q,B => settle P W q B
  | depth+1,W,q,B =>
    match q.cut extra with
    | none => settle P W q B
    | some along =>
      let m := q.midline along
      let C := process extra P depth (W.branch along false) (q.branch m along false) B
      process extra P depth (W.branch along true) (q.branch m along true) C

def collect {r : Fin 13 → Nat} {c : Nat} (Z : Test r c) (P : Sheet (n+1)) :=
  walk (fun B v => process Z.extra P Z.depth (Z.spacing v) (Z.quad v) B) (Book.empty (n+1))

def cost (V : Sheet n) (a : Charge n) :=
  let m := a.piece.amount
  let w := a.weights
  let low := if m == 0 then 0 else w.price V a.piece.lo * m
  let high := if m == w.weight then 0 else w.price V a.piece.hi * (w.weight - m)
  max 0 (low + high - a.available)

def score {r : Fin 13 → Nat} {k : Nat}
    (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let Z : Test r k := ⟨D,signedData noLoss D I c t J,dy,gamma,extra,depth⟩
  let B := collect Z P
  let V := B.prices U M q
  V.passes V && fits (B.entries.foldl (fun z a => z + cost V a) 0)

end Predict

end N18.Radial.Fast.Refine
