import N18.Radial.ChartFirstQuick

namespace N18.Radial.Fast.Refine


namespace ByRule

abbrev Rule (n : Nat) := Book n → Weights → Int → Book n

variable {n k : Nat} {r : Fin 13 → Nat}

def settle (pay : Rule n) (W : Spacing) (q : Quad) (B : Book n) :=
  let w := save2 W.weight
  let signs := q.signs
  let step (D : Book n) (u v : Bool) :=
    let a := q.corner u v
    pay D (a.weight (w.get u)) (a.charge signs)
  step (step (step (step B false false) false true) true false) true true

def process (extra : Bool) (pay : Rule n) :
    Nat → Spacing → Quad → Book n → Book n
  | 0,W,q,B => settle pay W q B
  | depth+1,W,q,B =>
    match q.cut extra with
    | none => settle pay W q B
    | some along =>
      let m := Eager.midline q along
      let C := process extra pay depth (W.branch along false) (q.branch m along false) B
      process extra pay depth (W.branch along true) (q.branch m along true) C


open Pooled

def refined (Z : Test r k) (D : Pattern r k) (pay : Rule n)
    (B : Book n) (x : Cell r k) :=
  if divided D x then process Z.extra pay Z.depth (Z.spacing x) (Z.quad x) B else B

def single (Z : Test r k) (D : Pattern r k) (pay : Rule n)
    (B : Book n) (p : Vertex r k) :=
  let m := total D p
  if m = 0 then B else
    let a := spot Z p
    pay B (a.weight m) (best a)


def raw (Z : Test r k) (pay : Rule n) :=
  let D := Pooled.layout Z
  let A := walk (refined Z D pay) (Book.empty n)
  walk (single Z D pay) A

def shifted {s : Fin 13 → Nat} (e : r = s) (Z : Test r k) (pay : Rule n) :=
  raw (r:=s) (e ▸ Z) pay

def collect (Z : Test r k) (pay : Rule n) :=
  let R := cache r
  shifted (s:=R.get) (Pooled.rows_eq r) Z pay

def score (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (M : Market) (X : Signed (fun i => r i+1) (k+1)) (pay : Rule n)
    (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let Z : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  let B := collect Z pay
  let V := B.prices U M q
  V.passes V && fits (B.entries.foldl (fun z a => z + Dense.cost V a) 0)

end ByRule

namespace Quick
variable {n k : Nat} {r : Fin 13 → Nat}

def score (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (M : Market) (X : Signed (fun i => r i+1) (k+1))
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  ByRule.score D U dy M X (assign (guide P)) extra depth q gamma fits

def atPoint (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (I : Input) (J : Edges.Store) (M : Market) (c t : Word)
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  score D U dy M (signedData noLoss D I c t J) P extra depth q gamma fits

end Quick

end N18.Radial.Fast.Refine
