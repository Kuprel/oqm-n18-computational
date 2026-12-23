import N18.Radial.ChartFirstShared

namespace N18.Radial.Fast.PriceRows.Tiers

open Refine

variable {n k : Nat} {r : Fin 13 → Nat}

def atPoint (dual : Bool) (D : Board (fun i => r i+1) (k+1)) (U : Reserve)
    (dy : Cache 13 Word) (I : Input) (J : Edges.Store) (M : Market) (W : Sheet 1)
    (c t : Word) (P : Sheet (n+1)) (extra : Bool) (depth q : Nat)
    (gamma : Word) (fits : Int → Bool) :=
  let X := ShortProduct.Charges.field D I c t J
  let Z : Test r k := ⟨D,X,dy,gamma,extra,depth⟩
  let B := Shared.collect Z (Direct.assign (table P))
  let V := if dual then prices B U M W q else actual M (B.balance U) q
  V.passes V && fits (debit B V)

end N18.Radial.Fast.PriceRows.Tiers
