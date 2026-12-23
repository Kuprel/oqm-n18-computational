import N18.Radial.ChartFastShelf

namespace N18.Radial.Fast.Limb

def scale : Int := 2199023255552

@[inline] def small (x : Int) : Bool := decide (0 ≤ x ∧ x < 4611686018427387904)

@[inline] def word (x : Int) : UInt64 := x.toNat.toUInt64

/-- Fixed-point products with the generic implementation as a fallback. -/
def times (x y : Int) :=
  if small x && small y then
    let t := rounded (word x) (word y) true
    if t == failed then prodUp x y else -t.toInt
  else prodUp x y

/-- Exact quotient and remainder for use in twelve-term dot products. -/
def pair (x y : Int) : Int × Int :=
  if small x && small y && leading (word x) (word y) < 549755813888 then
    ((quotient (word x) (word y)).toNat, (word x * word y % 2199023255552).toNat)
  else
    let z := x*y
    (z/scale,z%scale)

@[inline] def plus (x y : Int × Int) := (x.1+y.1,x.2+y.2)

@[inline] def ceil (x : Int × Int) := x.1 + up x.2 scale

variable {n : Nat}

def six (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → Int) :=
  let evaluate := fun b => pair (v b) (P.atKey k (j,b))
  plus (plus (evaluate (true,0)) (plus (evaluate (true,1)) (evaluate (true,2))))
    (plus (evaluate (false,0)) (plus (evaluate (false,1)) (evaluate (false,2))))

def price (P : Sheet n) (w : Weights) (k : Fin n) :=
  ceil (plus (six P k w.first w.low) (six P k w.second w.high))

def scatter (P : Sheet n) (k : Fin n) (j : Fin 22) (v : Slot → Int) (m : Int) :=
  let a := P.insert k (j,true,0) (times m (v (true,0)))
  let b := a.insert k (j,true,1) (times m (v (true,1)))
  let c := b.insert k (j,true,2) (times m (v (true,2)))
  let d := c.insert k (j,false,0) (times m (v (false,0)))
  let e := d.insert k (j,false,1) (times m (v (false,1)))
  e.insert k (j,false,2) (times m (v (false,2)))

def deposit (P : Sheet n) (k : Fin n) (w : Weights) (m : Int) :=
  if m = 0 then P else
    let l := scatter P k w.first w.low m
    scatter l k w.second w.high m

def update (P : Sheet n) (w : Weights) (s : Piece n) :=
  deposit (deposit P s.lo w s.amount) s.hi w (w.weight-s.amount)

def numerator (w : Weights) (s : Piece n) (V : Sheet n) :=
  (if s.amount == 0 then 0 else price V w s.lo * s.amount) +
    (if s.amount == w.weight then 0 else price V w s.hi * (w.weight-s.amount))

end N18.Radial.Fast.Limb
