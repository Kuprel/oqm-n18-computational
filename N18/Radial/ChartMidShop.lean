import N18.Radial.ChartLatitudeRetail

namespace N18.Radial.Fast.ShortProduct.Shop

@[inline] def zero := (0:UInt64).toInt64

@[inline] def low (s : Bool) (x : @& Word) := if s then x.lo else -x.hi
@[inline] def high (s : Bool) (x : @& Word) := if s then x.hi else -x.lo

@[inline] def active (s : Bool) (v x : @& Word) :=
  if high s v < zero then zero
  else if low s v < zero then min (low s x) zero
  else low s x

@[inline] def bill (s : Bool) (v w x y : @& Word) :=
  Diagonal.pos (-(active s v x + active s w y))

@[inline] def narrow (x : @& Retail.Piece) :=
  Bolt.nearby x.value && Bolt.nearby x.spot && Diagonal.narrow x.diag

def fee (s : Bool) (x y : @& Retail.Piece) :=
  let a := bill s x.value y.value x.diag.f.f y.diag.f.f
  let b := bill s x.value y.value x.diag.f.t y.diag.f.t
  let c := bill s x.value y.value x.diag.t.f y.diag.t.f
  let d := bill s x.value y.value x.diag.t.t y.diag.t.t
  (a+b+c+d+7)/8

def price (s : Bool) (x y : @& Retail.Piece) : Int :=
  (Diagonal.part s x.spot + Diagonal.part s y.spot + fee s x y).toNat

/-- For both signs protect all endpoint sums by one common range check. -/
def both (x y : @& Retail.Piece) : Two Int :=
  if narrow x && narrow y then ⟨price true x y,price false x y⟩
  else ⟨Retail.price true x y,Retail.price false x y⟩

end N18.Radial.Fast.ShortProduct.Shop
