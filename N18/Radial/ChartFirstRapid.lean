import N18.Radial.ChartFirstFusedField
import N18.Radial.ChartFirstTiers

namespace N18.Radial.Fast.PriceRows.Rapid

variable {r : Fin 13 → Nat} {k n : Nat} (D : Board r k) (X : Field r k) (M : Market) (q : Nat)

def bump (P V : Sheet (n+1)) : Sheet (n+1) :=
  Sheet.tabulate fun j i =>
    let p := P.atKey j i
    let d := V.atKey j i - p
    if d ≤ 0 then p else p+d+min (d/2) (p/100) + 100

def invoice (z : Word) (P : Sheet (n+1)) := Direct.lower ⟨P,z,false⟩ D X

def repair (z : Word) : Nat → Sheet (n+1) → Bool
  | 0,P =>
    let B := invoice D X z P
    decide (B.errors = 0) && P.passes (Tiers.actual M B q)
  | fuel+1,P =>
    let B := invoice D X z P
    let V := Tiers.actual M B q
    decide (B.errors = 0) && (P.passes V || repair z fuel (bump P V))

def settle (z : Word) (P : Sheet (n+1)) (fits : Int → Bool) :=
  let B := Direct.upper ⟨P,z,true⟩ D X
  let V := Tiers.actual M B.skeleton q
  decide (B.errors = 0) && fits (due B V) && V.passes V

end N18.Radial.Fast.PriceRows.Rapid
