import N18.Radial.ChartTinyDeltaRain
import N18.Radial.ChartTinyDeltaGust

namespace N18.Radial.TinyNative.Delta

namespace Storm

def joined (i j : Key) := decide ((i.val < 9 ∧ 9 ≤ j.val ∧ j.val < 16) ∨
  (j.val < 9 ∧ 9 ≤ i.val ∧ i.val < 16))

def delta (k : Key) : Rat :=
  let a : Array Rat := #[0,0,0,1/200,13/200,7/50,13/50,23/50,18/25,0,0,1/12,1/4,5/12,7/12,3/4]
  a[k.val]?.getD 0

def shift (k : Key) : Rat := Rain.shift k - delta k

def frac (i j : Axis) :=
  Foam.weight (delta i.1) i.2.2 * Foam.weight (delta j.1) j.2.2 -
    (Rain.slope i.1 * j.2.2.val/2 + Rain.slope j.1 * i.2.2.val/2 + max (Rain.fee i.1) (Rain.fee j.1))

def value (U : TinyNative.Cells) (i j : Axis) :=
  let k := (i.1,true,i.2.2)
  let a := U k (j.1,true,j.2.2)
  let b := U k (j.1,false,j.2.2)
  let m := fun x : Rat => ((1+x)*a+(1-x)*b)/2
  max (m (frac i j)) (m (TinyNative.Delta.Orbit.share i j))

@[noinline] def board (U W : TinyNative.Cells) :=
  tabulate fun i => tabulate fun j =>
    if joined i.1 j.1 then value U i j else W i j

def bound (b : Bool) (z : Rat) :=
  if b then if z < 51/1000 then 3/50 else if z < 19/200 then 3/250 else 9/100-z
  else if z < 1/6 then 13/100 else 1/12-z

def held (P : Position) (b : BandData) :=
  (!b.k.straight) || decide (rat (Vane.longitude P).b ≤ bound b.b (rat P.z.b))

def fixed (t : Sky.Tile) := held t.P t.y.b

open Quick

@[noinline] def rows (d : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  ts.map fun t => Cloud.Cache.mk (fixed t) (Fjord.retain q d.nodes d.rates d.frame p R b F t)

@[noinline] def rapid (rates : @& PairedRates.Bundle) (d : Desk)
    (p : Directed.Pair) (ts : List Sky.Tile) :=
  (Gust.layers rates d p ts).map fun l => Cloud.Cache.mk (fixed l.site) l.blocks

end Storm

end N18.Radial.TinyNative.Delta
