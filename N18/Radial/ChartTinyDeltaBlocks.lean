import N18.Radial.ChartTinyDeltaEvents

namespace N18.Radial.TinyNative.Delta


abbrev Row (α : Type) := Vector α 3
abbrev Shelf (α : Type) := Vector (Row α) 22
abbrev Values := Shelf Rat

@[noinline] def create {α : Type} (f : Axis → α) : Shelf α :=
  Vector.ofFn fun i => Vector.ofFn fun j => f (i,true,j)

def entry {α : Type} (v : Shelf α) (i : Axis) := (v.get i.1).get i.2.2

def every (f : Axis → Bool) :=
  (List.finRange 22).all fun i => (List.finRange 3).all fun j => f (i,true,j)

def contract (U : Cells) (v : Values) : Values :=
  create fun i => sum fun j => U i j * entry v j

structure Weights where
  low : Rat
  high : Rat
  deriving Repr

def atPair (x y : Rat) (v : Row Rat) :=
  ((1-x)*(1-y))*v.get 0 + (x+y-2*x*y)*v.get 1 + (x*y)*v.get 2

def Weights.price (q : Weights) (v : Row Rat) :=
  max (atPair q.low q.low v) (max (atPair q.low q.high v) (atPair q.high q.high v))

structure Envelope where
  caps : List (Key × Rat)
  weights : Weights
  mass : Row Rat

namespace Envelope

def height : List (Key × Rat) → Key → Rat
  | [],_ => 0
  | (i,h)::xs,k => if i = k then h else height xs k

def cap (e : Envelope) (i : Axis) := height e.caps i.1 * e.mass.get i.2.2

def bound (xs : List (Rat × Rat)) :=
  let a := xs.foldl (fun x y => min x y.2) 100
  let b := xs.foldl (fun x y => max x y.2) 0
  min b (a+(xs.map fun z => z.1*(z.2-a)).sum)

def upper (e : Envelope) (p : Values) :=
  bound <| e.caps.map fun u => (u.2,e.weights.price (p.get u.1))

end Envelope

/-- A normalized radial interval. A point of the interval with fraction
z has cost at least (1-z)*low+z*high. The active part ends at frac. -/
structure Block where
  e : Envelope
  low : Rat
  high : Rat
  frac : Rat

namespace Block

def mass (B : Block) (i : Axis) :=
  let a := Envelope.height B.e.caps i.1
  if a = 0 then 0 else a * B.e.mass.get i.2.2 * B.frac

def cash (B : Block) (z : Rat) := (1-z)*B.low + z*B.high

def bid (B : Block) (p : Values) : Bid :=
  let v := max (1/1000000000000) (B.e.upper p)
  ticket (max 0 B.low / v) (max 0 (B.cash B.frac) / v)

def limit (B : Block) (p : Values) :=
  let v := B.e.upper p
  if v < B.low then 0
  else if B.low < B.high then min B.frac ((v-B.low)/(B.high-B.low))
  else B.frac

def trim (B : Block) (p : Values) : Option Block :=
  let f := B.limit p
  if 0 < f then some { B with frac := f } else none

end Block

def sift (bs : List Block) (p : Values) := bs.filterMap fun B => B.trim p

@[noinline] def totals (bs : List Block) : Values :=
  create fun i => (bs.map fun B => B.mass i).sum

def update (c : Values) (bs : List Block) : Values :=
  let g := totals bs
  create fun i => min (entry c i) (entry g i)

def bids (bs : List Block) (w : Values) :=
  bs.map fun B => (B,B.bid w)

def events (ts : List (Block × Bid)) (i : Axis) :=
  ts.flatMap fun t => t.2.entries (t.1.mass i)

@[noinline] def charges (bs : List Block) (w : Values) : Values :=
  let ts := bids bs w
  create fun i => toQ (schedule (events ts i))

def complete (U : Cells) (w p : Values) (bs : List Block) :=
  let r := charges bs w
  let b := contract U (create fun i => entry p i * entry r i)
  every fun i => decide (0 < entry w i ∧ 0 < entry p i ∧ 0 < entry r i ∧
    entry b i ≤ entry p i * entry w i)

end N18.Radial.TinyNative.Delta
