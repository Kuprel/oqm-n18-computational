import N18.Radial.ChartMidMeter
import N18.Radial.ChartMidStamp

namespace N18.Radial.Fast.PriceRows.Meter

open Clerk (Cell Account Item Register)
open PackedCost (term merge)
open Refine.Latitude
variable {r : Fin 13 → Nat} {k n : Nat}

def extend (P : @& Table n) (z : Total) (p : @& Item n) : Total :=
  let v := p.cell
  let w := v.z.w
  let s := p.part
  let x := if s.amount == 0 then 0 else Tender.value P w v.a v.b s.lo
  let y := if s.amount == w.weight then 0 else Tender.value P w v.a v.b s.hi
  let a := term p.m w.weight
  let b := merge (merge (term x s.amount) (term y (w.weight-s.amount))) (term p.fee w.weight)
  append z a b (fun _ => max (p.m*w.weight) (x*s.amount + y*(w.weight-s.amount) + p.fee*w.weight))

def due (D : Account n) (V : Sheet n) :=
  (D.charges.foldl (extend (table V)) (.small ⟨0,0⟩)).value

def settle (D : Register r k) (X : Field r k) (M : Market) (q : Nat)
    (z : Word) (P : Sheet (n+1)) (fits : Int → Bool) :=
  let B := Stamp.upper ⟨P,z,true⟩ D X
  let V := Tiers.actual M B.totals q
  decide (B.errors = 0) && fits (due B V) && V.passes V

end N18.Radial.Fast.PriceRows.Meter
