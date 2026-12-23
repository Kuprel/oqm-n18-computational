import N18.Radial.ChartMidSecantPrice
import N18.Radial.ChartMidTickets

namespace N18.Radial.TinyNative.Delta.Quick.Ticks

def denominator (v : Row Rat) : Int :=
  (v.get 0).den * (v.get 1).den * (v.get 2).den

def numerators (v : Row Rat) : Row Int :=
  let a := v.get 0
  let b := v.get 1
  let c := v.get 2
  ⟨#[a.num*b.den*c.den, b.num*a.den*c.den, c.num*a.den*b.den],rfl⟩

structure Column where
  d : Int
  slopes : Slopes.Coefficients

def column (v : Row Rat) : Column :=
  ⟨denominator v,Slopes.coefficients (numerators v)⟩

abbrev Table := Vector Column 22

@[noinline] def table (w : Values) : Table := Vector.ofFn fun i => column (w.get i)

def decode (d n : Int) := (n : Rat) / ((d*sq : Int) : Rat)

def Column.top (q : Column) (x y : Int) :=
  decode q.d (Slopes.priceAt x y q.slopes)

def scaled (a : Rat) := a.num * radix / (a.den : Int)
def exactAt (a : Rat) (n : Int) := decide (a.num * radix = n*a.den)

def upper (t : Table) (w : Values) (e : Envelope) :=
  let x := scaled e.weights.low
  let y := scaled e.weights.high
  if exactAt e.weights.low x && exactAt e.weights.high y then
    Envelope.bound <| e.caps.map fun u => (u.2,(t.get u.1).top x y)
  else e.upper w

def bid (t : Table) (w : Values) (b : Block) :=
  let v := max (1/1000000000000) (upper t w b.e)
  ticket (max 0 b.low / v) (max 0 (b.cash b.frac) / v)

@[noinline] def offer (bs : List Block) (w : Values) :=
  let t := table w
  bs.map fun b => (b,bid t w b)

@[noinline] def arrange (ys : List Block) (w : Values) :=
  sorted (offer ys w)

@[noinline] def charges (ys : List Block) (w : Values) : Values :=
  let es := entries (offer ys w)
  create fun i => toQ (schedule (entry es i))

def refineWeights (U : Cells) (bs : List Block) : Nat → Values → Values
  | 0,w => w
  | n+1,w => refineWeights U bs n (nextWeights U w (charges bs w))

end N18.Radial.TinyNative.Delta.Quick.Ticks
