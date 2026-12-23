import N18.Radial.ChartFirstPacked

namespace N18.Radial.Fast.PackedCost

variable {n k : Nat} {r : Fin 13 → Nat}

def certify (Q : Bid n) (D : Totals (n+1)) (z : Site) (m : Int) :=
  let w := z.w
  let b := Limb.choose (price Q.prior w) (m-Q.pay w) w.weight
  let s := b.part
  let bill := b.x*s.amount + b.y*(w.weight-s.amount)
  Totals.mk (update D.booked w s) (D.spare+z.spare) (D.zero+z.zero) D.gross
    (D.errors+if bill ≤ m*w.weight then 0 else 1)

def upper (Q : Bid n) (D : Board r k) (x : Field r k) :=
  Limb.walk (apply Q) D x (Pending.empty (n+1))

def lower (Q : Bid n) (D : Board r k) (x : Field r k) :=
  Limb.walk (certify Q) D x (Totals.empty (n+1))

open Refine

def score (dual : Bool) (D : Board (fun i => r i+1) (k+1)) (U : Reserve) (dy : Cache 13 Word)
    (M : Market) (W : Sheet 1) (X : Signed (fun i => r i+1) (k+1))
    (P : Sheet (n+1)) (extra : Bool) (depth q : Nat) (gamma : Word) (fits : Int → Bool) :=
  let Z : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  let B := ByRule.collect Z (assign (Quick.guide P))
  let V := if dual then Cap.prices B U M W q else B.prices U M q
  V.passes V && fits (B.entries.foldl (fun z a => z + cost V a) 0)

def atPoint (dual : Bool) (D : Board (fun i => r i+1) (k+1)) (U : Reserve)
    (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : Nat)
    (gamma : Word) (fits : Int → Bool) :=
  score dual D U dy M W (FixedTilt.field D I c t J) P extra depth q gamma fits



end N18.Radial.Fast.PackedCost
