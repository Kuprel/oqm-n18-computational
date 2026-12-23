import N18.Radial.ChartTinyNativePilot

namespace N18.Radial.TinyNative.Delta


/-- The jump of the scaled density at an integer price. -/
structure Event where
  p : Int
  d : Int
  deriving Repr

/-- The bounds for a uniform interval are quadratic Bernstein controls.
An invalid control with zero denominator is rejected. -/
def charge (x y : Int) :=
  if 0 < y then (x+y-1) / y
  else if x = 0 && y = 0 then 0 else -1

def search : List Event → Int → Int → Int → Int → Int → Int
  | [],_,d,_,_,r => if d = 0 then r else -1
  | e::es,p,d,m,b,r =>
    let h := d * (e.p-p)
    let k := m + h
    let f := b + (e.p+p)*h
    let s := charge (m*k) (b+p*h)
    let t := charge (k*k) f
    if p ≤ e.p && 0 ≤ d && 0 ≤ s && 0 ≤ t then
      search es e.p (d+e.d) k f (max r (max s t))
    else -1

def schedule (q : List Event) := search (q.mergeSort fun a b => a.p ≤ b.p) 0 0 0 0 1

def scale : Int := 1000000000000
def toQ (x : Int) : Rat := x / (scale : Rat)

structure Bid where
  a : Int
  b : Int
  deriving Repr

def ticket (x y : Rat) : Bid :=
  let b := (y*scale).floor
  ⟨min (b-1) (x*scale).floor,b⟩

def Bid.density (j : Bid) (v : Rat) : Int :=
  -(-v * (scale : Rat) * scale / (j.b-j.a : Rat)).floor

def Bid.entries (j : Bid) (v : Rat) : List Event :=
  if v = 0 then []
  else
    let d := j.density v
    [⟨j.a,d⟩,⟨j.b,-d⟩]

end N18.Radial.TinyNative.Delta
