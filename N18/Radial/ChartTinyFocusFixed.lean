import N18.Radial.ChartTinyFocusBook

namespace N18.Radial.TinyNative.Delta.Shifted
open N18.Radial.Fast

namespace Meter
open Quick

abbrev Grid := Index Int

def series (v : Axis → Rat) : Grid := tabulate fun i => Quick.up (v i)
def unit := Current.unit cube.toNat

structure Rate where
  x : Int
  y : Int
  lon : Word
  caps : List (Key × Int)

def rate (P : Vane.Pane) : Rate :=
  ⟨Quick.down P.e.weights.low,Quick.down P.e.weights.high,P.y,P.e.caps.map fun k => (k.1,Quick.up k.2)⟩

def signed (z : Word) (p : Grid) (k : Key) : Row Int :=
  Vector.ofFn fun j => Current.roof z (p.get (k,true,j)) (p.get (k,false,j))

def billing (vs : List (Int × Int)) :=
  let a := vs.foldl (fun x y => min x y.2) (100*unit)
  let b := vs.foldl (fun x y => max x y.2) 0
  min (b*radix) (a*radix+(vs.map fun z => z.1*(z.2-a)).sum)

def due (r : Rate) (p : Grid) :=
  let xs := r.caps.map fun k => (k.2,price r.x r.y (signed r.lon p k.1))
  upDiv (billing xs) unit

structure Fee where
  lo : Int
  hi : Int
  rent : Int
  slope : Int

def fee (c : Charge) (u : Rat) : Fee :=
  ⟨Quick.down c.start,Quick.up u,Quick.down c.floor,Quick.down c.slope⟩

def extent (f : Fee) (p : Int) :=
  if p < f.rent then 0 else
    if 0 < f.slope then min f.hi (upDiv (max 0 p * radix) f.slope)
    else f.hi

def width (f : Fee) (p : Int) := max 0 (extent f p - f.lo)

end Meter

end N18.Radial.TinyNative.Delta.Shifted
