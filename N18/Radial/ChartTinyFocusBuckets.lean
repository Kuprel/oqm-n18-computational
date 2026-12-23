import N18.Radial.ChartTinyFocusFixed

namespace N18.Radial.TinyNative.Delta.Shifted
open N18.Radial.Fast

namespace Meter
open Quick

structure Pair where
  height : Int
  full : Int

def charge (A : MeanPanel) (i : Axis) : Pair :=
  ⟨max 0 (Quick.up (Shifted.height A.pane i * A.angle)),
    max 0 (Quick.up (mean A.pane A.full i))⟩

def weigh (w : Int) (z : Pair) := min (w*z.height) (radix*z.full)

structure Entry where
  k : Key
  pos : Row Pair
  neg : Row Pair

def row (A : MeanPanel) (k : Key) (b : Bool) :=
  Vector.ofFn fun j : Fin 3 => charge A (k,b,j)

def datum (A : MeanPanel) (k : Key) := Entry.mk k (row A k true) (row A k false)

def add (w : Int) (v : Grid) (e : Entry) : Grid :=
  let a := Vector.ofFn fun j => weigh w (e.pos.get j)
  let b := Vector.ofFn fun j => weigh w (e.neg.get j)
  ⟨Quick.pay v.pos a (e.k,1),Quick.pay v.neg b (e.k,1)⟩

structure Bucket where
  price : Rate
  cut : Fee
  entries : List Entry

def fill (A : MeanPanel) : Bucket :=
  ⟨rate A.pane,fee A.cost A.u,A.pane.e.caps.map (fun k => datum A k.1)⟩

def bucketWidth (p : Grid) (B : Bucket) := width B.cut (due B.price p)

def collect (p v : Grid) (B : Bucket) :=
  let w := bucketWidth p B
  if w = 0 then v else B.entries.foldl (add w) v

def decode (n : Int) := rat n / (radix : Rat)

@[noinline] def arrange (ts : List MeanPanel) := ts.map fill

@[noinline] def tally (ts : List Bucket) (p : Grid) : Index Rat :=
  let s := ts.foldl (collect p) (Index.mk Quick.empty Quick.empty)
  tabulate fun i => decode (s.get i)

end Meter

end N18.Radial.TinyNative.Delta.Shifted
