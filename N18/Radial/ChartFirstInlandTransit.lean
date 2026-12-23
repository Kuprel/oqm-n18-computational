import N18.Radial.ChartMidTickPrice
import N18.Radial.ChartFirstInlandPassage

namespace N18.Radial.TinyNative.Delta.Quick.Transit

structure State where
  d : Int
  q : Slopes.Book

@[noinline] def state (w : Values) : State :=
  let p := Hull.fund w
  ⟨p.d * sq,Slopes.book p.w⟩

def quote (u d : Int) (s : Int) (r : Nat) :=
  (max 0 s * (scale*scale*d)) / ((r * (max d (scale*u)).toNat : Nat) : Int)

def ticketAt (u d : Int) (l h f : Rat) : Bid :=
  let s := (f.den - f.num)*l.num*h.den + f.num*h.num*l.den
  let r := f.den*l.den*h.den
  let b := quote u d s r
  ⟨min (b-1) (quote u d l.num l.den),b⟩

def boundPair (l h f a b : Rat) (p q d : Int) : Bid :=
  let z := min (min (100*d) p) q
  let t := max (max 0 p) q
  let u : Int := a.den*b.den
  let v := min (t*u) (z*u + a.num*b.den*(p-z) + b.num*a.den*(q-z))
  ticketAt v (d*u) l h f

def pricePair (s : State) (l h f : Rat) (a b : Key × Rat) (x y : Int) :=
  let p := Slopes.priceAt x y (s.q.get a.1)
  let q := Slopes.priceAt x y (s.q.get b.1)
  boundPair l h f a.2 b.2 p q s.d

def bid (s : State) (t : Ticks.Table) (w : Values) (b : Block) :=
  match b.e.caps with
  | [i,j] =>
    let x := Ticks.scaled b.e.weights.low
    let y := Ticks.scaled b.e.weights.high
    if Ticks.exactAt b.e.weights.low x && Ticks.exactAt b.e.weights.high y then
      pricePair s b.low b.high b.frac i j x y
    else Ticks.bid t w b
  | _ => Ticks.bid t w b

@[noinline] def offer (bs : List Block) (w : Values) :=
  let s := state w
  let t := Ticks.table w
  bs.map fun b => (b,bid s t w b)

@[noinline] def arrange (ys : List Block) (w : Values) :=
  Ticks.sorted (offer ys w)

@[noinline] def charges (ys : List Block) (w : Values) : Values :=
  let es := Ticks.entries (offer ys w)
  create fun i => toQ (schedule (entry es i))

end N18.Radial.TinyNative.Delta.Quick.Transit
