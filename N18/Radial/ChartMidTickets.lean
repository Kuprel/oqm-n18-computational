import N18.Radial.ChartTinyDeltaCache

namespace N18.Radial.TinyNative.Delta.Quick.Ticks

/-- The three rational factors need no intermediate reduction before the last
integer quotient. The slow branch covers an arbitrary reversed bid. -/
def density (q : Bid) (a m f : Rat) :=
  if q.a ≤ q.b then
    let den := a.den * m.den * f.den * (q.b-q.a).toNat
    let num := -(a.num*m.num*f.num) * (scale*scale)
    (-(num / (den : Int)))
  else q.density (a*m*f)

def emit (q : Bid) (a m f : Rat) (tail : List Event) :=
  if a = 0 ∨ m = 0 ∨ f = 0 then tail
  else
    let d := density q a m f
    ⟨q.a,d⟩ :: ⟨q.b,-d⟩ :: tail

abbrev Records := Shelf (List Event)

def empty : Records := Vector.replicate 22 (Vector.replicate 3 [])

/-- Updating back to front preserves the first matching cap in a repeated row. -/
def post (q : Bid) (R : Row Rat) (f : Rat) (tail : Records) :
    List (Key × Rat) → Records
  | [] => tail
  | (k,a)::cs =>
    let row := tail.get k
    let next := post q R f tail cs
    next.set k.val (Vector.ofFn fun j => emit q a (R.get j) f (row.get j)) k.isLt

def append (t : Block × Bid) (tail : Records) :=
  post t.2 t.1.e.mass t.1.frac tail t.1.e.caps

@[noinline] def entries (ts : List (Block × Bid)) : Records :=
  ts.foldr append empty

@[noinline] def sorted (ts : List (Block × Bid)) : Records :=
  let e := entries ts
  create fun i => (entry e i).mergeSort fun l r => l.p ≤ r.p

end N18.Radial.TinyNative.Delta.Quick.Ticks
