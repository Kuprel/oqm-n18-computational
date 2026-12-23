import N18.Radial.ChartMidBracket
import N18.Radial.ChartFirstRapid

namespace N18.Radial.Fast.PriceRows.Clerk

open Refine.Latitude
variable {n : Nat}

structure Cell where
  z : Site
  a : Block
  b : Block
  ha : a = row z.w.low
  hb : b = row z.w.high

def cell (z : Site) : Cell := ⟨z,row z.w.low,row z.w.high,rfl,rfl⟩

def finish (P : @& Table n) (v : @& Cell) (m : Int) (i j : Fin n) :=
  let w := v.z.w
  let x := Tender.value P w v.a v.b i
  if x ≤ m then
    let y := Tender.value P w v.a v.b j
    (Limb.split i j x y m w.weight).part
  else Piece.mk i j (max 0 w.weight)

/-- Test intermediate prices by enclosure. Only the two selected prices
are needed to compute the precise shares. -/
def search (P : @& Table n) (v : @& Cell) (m : Int) :
    Nat → Fin n → Fin n → Piece n
  | 0,i,j => finish P v m i j
  | fuel+1,i,j =>
    if j.val ≤ i.val + 1 then finish P v m i j else
      let k : Fin n := ⟨(i.val+j.val)/2,by omega⟩
      if Bracket.less P v.z.w v.a v.b k m then search P v m fuel k j
      else search P v m fuel i k

def choose (P : @& Table (n+1)) (v : @& Cell) (m : Int) :=
  let top := Fin.last n
  if Bracket.less P v.z.w v.a v.b top m then Piece.mk top top v.z.w.weight
  else search P v m 16 0 top

def pay (z : Word) (w : @& Weights) := (ShortProduct.Bolt.mul z w.nominal).b

end N18.Radial.Fast.PriceRows.Clerk
