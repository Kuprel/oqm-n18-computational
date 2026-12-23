import N18.Radial.ChartMidOutline

namespace N18.Radial.TinyNative.Delta.Quick.Fees
open N18.Radial.Fast

def empty : Values := Vector.replicate 22 (Vector.replicate 3 0)

def post (R : Row Rat) (f : Rat) (tail : Values) : List (Key × Rat) → Values
  | [] => tail
  | (k,a)::cs =>
    let row := tail.get k
    let next := post R f tail cs
    next.set k.val (Vector.ofFn fun j => a*R.get j*f+row.get j) k.isLt

def push (b : Block) (tail : Values) := post b.e.mass b.frac tail b.e.caps

@[noinline] def totals (bs : List Block) := bs.foldr push empty

def fixed (g : Base) :=
  let J := (g.c.prod g.t.normal).prod g.ik
  J.prod J

def ridge (g : Base) (z : Word) (b : BandData) (x : Word) (P : Position) : Beam :=
  let e := (P.e.flip b.dir).prod g.c
  let a := Word.one.add ((e.prod g.t).flip b.pos)
  let v := (g.t.prod (x.prod z)).add (g.w.prod P.side)
  let k := e.prod v
  ⟨rat a.a,rat k.a⟩

def loss (F : Outline.Family) (g : Base) (z : Word) (b : BandData) (l u : Rat) : List Block :=
  if b.north then [] else
  let x := b.shift l u
  let P := project g b.a.lon x
  let f := (ridge g z b x P).breakpoint l u
  if l < f then
    let e := if f = u then Outline.mask F g b l u P
      else Outline.mask F g b l f (sweepAt g b l f)
    [⟨e,0,0,1⟩]
  else []

@[noinline] def chargeFor (x : Desk) (ts : List Parcel) :=
  let F := Outline.family x.nodes
  let z := fixed x.frame
  let dropped := ts.flatMap fun y => loss F x.frame z y.b y.l y.u
  contract x.kernel (totals dropped)

end N18.Radial.TinyNative.Delta.Quick.Fees
