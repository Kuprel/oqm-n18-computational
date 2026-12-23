import N18.Radial.ChartMidPlank

namespace N18.Radial.Fast.Refine.Latitude.Bracket

open PriceRows (Block)

/-- Enclose a twelve-product bill after discarding seventeen low bits
of each input. The discarded cross term is charged to the upper bound. -/
structure Approx where
  main : UInt64
  err : UInt64

@[inline] def high (x : UInt64) := x / 131072
@[inline] def term (x y : UInt64) :=
  let a := high x
  let b := high y
  Approx.mk (a*b) (a+b+1)

@[inline] def add (x y : Approx) :=
  Approx.mk (x.main+y.main) (x.err+y.err)

@[inline] def dot (x y : @& Block) :=
  let p := add (term x.a y.a) (add (term x.b y.b) (term x.c y.c))
  let q := add (term x.d y.d) (add (term x.e y.e) (term x.f y.f))
  add p q

@[inline] def test (v : Approx) (x : UInt64) (fallback : Unit → Bool) :=
  if x < v.main then false else if v.main+v.err ≤ x then true else fallback ()

variable {n : Nat}

def less (P : @& PriceRows.Table n) (w : @& Weights) (a b : @& Block)
    (k : Fin n) (m : Int) : Bool :=
  let t := P.blocks.get k
  let x := t.get w.first
  let y := t.get w.second
  let fallback := fun _ : Unit => decide (Tender.value P w a b k ≤ m)
  if a.valid && b.valid && x.valid && y.valid && PackedCost.fits m then
    test (add (dot a x) (dot b y)) (Limb.word m * 128) fallback
  else fallback ()

end N18.Radial.Fast.Refine.Latitude.Bracket
