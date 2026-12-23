import N18.Radial.ChartTinyDeltaSurf

namespace N18.Radial.TinyNative.Delta

namespace Rain

def joined (i j : Key) := decide ((i.val < 9 ∧ 9 ≤ j.val ∧ j.val < 16) ∨
  (j.val < 9 ∧ 9 ≤ i.val ∧ i.val < 16))

def shift (k : Key) : Rat :=
  if k.val < 2 then 3/50 else if k.val = 2 then 3/250
  else if 9 ≤ k.val ∧ k.val < 11 then 13/100 else 0

def slope (k : Key) : Rat :=
  if k.val < 2 then 9/50 else if k.val = 2 then 1/50
  else if 9 ≤ k.val ∧ k.val < 11 then 1/4 else 0

def fee (k : Key) : Rat :=
  if k.val < 2 then 3/500 else if k.val = 2 then 19/10000
  else if 9 ≤ k.val ∧ k.val < 11 then 27/1000 else 0

def frac (i j : Axis) :=
  Foam.weight 0 i.2.2 * Foam.weight 0 j.2.2 -
    (slope i.1 * j.2.2.val/2 + slope j.1 * i.2.2.val/2 + max (fee i.1) (fee j.1))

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
  if b then if z < 51/1000 then 3/50 else if z < 19/200 then 3/250 else (0:Rat)
  else if z < 1/6 then 13/100 else 0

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

end Rain

end N18.Radial.TinyNative.Delta
