import N18.Radial.ChartMidMeridianAside

namespace N18.Radial.TinyNative.Delta.Meridian.Bill
open Shifted Quick Fast

structure Line where
  base : Int
  slope : Int

def link (a b : Int) : Line := ⟨(a+b)*radix,a-b⟩

@[inline] def roof (l u : Int) (q : Line) :=
  q.base + (if q.slope ≤ 0 then l else u) * q.slope

def coeff (p : Meter.Grid) (k : Key) (j : Fin 3) :=
  link (p.get (k,true,j)) (p.get (k,false,j))

@[noinline] def ready (p : Meter.Grid) : Shelf Line :=
  Vector.ofFn fun k => Vector.ofFn (coeff p k)

/-- Bernstein values in both diagonal corners and the mixed corner. -/
@[inline] def amount (x y l m n : Int) :=
  let g := radix*(m-l)
  let h := n-m-(m-l)
  let a := radix*radix*l
  let b := a+x*g
  let f := g+x*h
  max (b+x*f) (max (b+y*f) (a+y*g+y*(g+y*h)))

@[inline] def price (x y : Int) (z : @& Word) (p : @& Shelf Line) (k : Key) :=
  let q := p.get k
  let a := roof (min z.a z.b) (max z.a z.b)
  amount x y (a (q.get 0)) (a (q.get 1)) (a (q.get 2))

@[inline] def due (r : Meter.Rate) (p : @& Shelf Line) :=
  let xs := r.caps.map fun k => (k.2,price r.x r.y r.lon p k.1)
  upDiv (Meter.billing xs) Meter.unit

def width (p : @& Shelf Line) (b : @& Meter.Bucket) :=
  Meter.width b.cut (due b.price p)

@[inline] def push (w : Int) (xs : Prices) (k : Key) (v : @& Row Meter.Pair) :=
  let row := xs.get k
  xs.set k.val (Vector.ofFn fun j => row.get j + Meter.weigh w (v.get j)) k.isLt

@[inline] def post (w : Int) (s : Meter.Grid) (e : @& Meter.Entry) : Meter.Grid :=
  ⟨push w s.pos e.k e.pos,push w s.neg e.k e.neg⟩

def add (p : @& Shelf Line) (v : Aside.Pending) (b : Meter.Bucket) :=
  let w := width p b
  if w = 0 then v else
    Aside.Pending.mk (b.entries.foldl (post w) v.sum) (b :: v.kept)

@[noinline] def assess (bs : List Meter.Bucket) (p : Meter.Grid) :=
  bs.foldl (add (ready p)) Aside.empty

@[noinline] def step (bs : List Meter.Bucket) (p : Axis → Rat) :=
  let v := assess bs (Meter.series p)
  (tabulate fun i => Meter.decode (v.sum.get i),v.kept.reverse)

end N18.Radial.TinyNative.Delta.Meridian.Bill
