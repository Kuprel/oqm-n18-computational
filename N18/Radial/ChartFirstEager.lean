import N18.Radial.ChartFirstCodec

namespace N18.Radial.Fast.Refine

namespace Eager

/-- Materialize both six-word vectors when building a midpoint. Keeping the
whole vector in this definition prevents eta expansion of a slot lookup
from rebuilding every ancestor at each multiply. -/
@[noinline] def average (p q : Slot → Int) : Six :=
  keep6 fun i => Spot.mean (p i) (q i)

def midpoint (a b : Spot) : Spot :=
  let l := average a.data.low b.data.low
  let h := average a.data.high b.data.high
  let w := { a.data with low := from6 l, high := from6 h }
  ⟨w,save2 (fun s => (a.signed.get s + b.signed.get s)/2),Spot.mean a.fee b.fee⟩

def midline (q : Quad) (along : Bool) :=
  save2 fun b =>
    if along then midpoint (q.corner false b) (q.corner true b)
    else midpoint (q.corner b false) (q.corner b true)

variable {n : Nat}

def process (extra : Bool) (P : Sheet (n+1)) :
    Nat → Spacing → Quad → Book (n+1) → Book (n+1)
  | 0,W,q,B => Predict.settle P W q B
  | depth+1,W,q,B =>
    match q.cut extra with
    | none => Predict.settle P W q B
    | some along =>
      let m := midline q along
      let C := process extra P depth (W.branch along false) (q.branch m along false) B
      process extra P depth (W.branch along true) (q.branch m along true) C

def collect {r : Fin 13 → Nat} {c : Nat} (Z : Test r c) (P : Sheet (n+1)) :=
  walk (fun B v => process Z.extra P Z.depth (Z.spacing v) (Z.quad v) B) (Book.empty (n+1))

def score {r : Fin 13 → Nat} {k : Nat}
    (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let Z : Test r k := ⟨D,signedData noLoss D I c t J,dy,gamma,extra,depth⟩
  let B := collect Z P
  let V := B.prices U M q
  V.passes V && fits (B.entries.foldl (fun z a => z + Predict.cost V a) 0)

end Eager

end N18.Radial.Fast.Refine
