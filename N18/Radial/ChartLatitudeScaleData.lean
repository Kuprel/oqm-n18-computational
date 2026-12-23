import N18.Radial.ChartTinyDeltaCache

namespace N18.Radial.TinyNative.Delta.Vary
open N18.Radial.Fast

/-- The constant term of a secondary band's lower affine bound, before multiplication by the bias. -/
def intercept (g : Base) (b : BandData) (l u : Rat) :=
  let x := b.shift l u
  let P := project g b.a.lon x
  let J := (g.c.prod g.t.normal).prod g.ik
  let v := (g.t.prod (x.prod (J.prod J))).add (g.w.prod P.side)
  rat ((P.e.flip b.dir).prod v).a

def lossRate (m a v l : Rat) :=
  max 0 (-v/a - l/m)

def residual (m a v l : Rat) :=
  max 0 (a*l + m * min v 0)

def length (m : Rat) (g : Base) (b : BandData) (l u : Rat) :=
  if b.north then 0
  else lossRate m (ridge g b l u).slope (intercept g b l u) l

def northRate (a d : Rat) := min a (2*a-d)

def part (m : Rat) (D : Key → Node) (g : Base) (b : BandData) (l u : Rat) : Block :=
  ⟨exposure D g b l u,0,0,length m g b l u/(u-l)⟩

def enough (D : Key → Node) (r : Rates) (g : Base) (p : Values) (b : BandData) (l u : Rat) :=
  if b.north then
    let a := lead r g b l u
    let d := debit D (exposure D g b l u) p (rat (sweepAt g b l u).z.a)
    decide (d ≤ a + min a (follow r g b l u))
  else decide (0 < (ridge g b l u).slope)

def kept (m : Rat) (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (b : BandData) (l u : Rat) : Block :=
  let e := exposure D g b l u
  let a := lead r g b l u
  if b.north then
    let s := northRate a (debit D e p (rat (sweepAt g b l u).z.a))
    ⟨e,s*l,s*u,1⟩
  else
    let z := (ridge g b l u).slope
    let y := residual m z (intercept g b l u) l
    ⟨e,a*y,a*(y+z*(u-l)),1⟩

end N18.Radial.TinyNative.Delta.Vary
