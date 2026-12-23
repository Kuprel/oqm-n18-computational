import N18.Radial.ChartMidStock

namespace N18.Radial.TinyNative.Delta.Quick.Outline
open N18.Radial.Fast

structure Ramp where
  a : Rat
  b : Rat
  slope : Rat

def ramp (a b : Rat) : Ramp := ⟨a,b,1/(b-a)⟩

def Ramp.height (x : Ramp) (z : Rat) :=
  if x.a < x.b then
    if z ≤ x.a then 0 else if x.b ≤ z then 1 else (z-x.a)*x.slope
  else rise x.a x.b z

structure Hat where
  id : Key
  up : Ramp
  down : Ramp

def hat (D : Key → Node) (i : Key) : Hat :=
  let n := D i
  ⟨i,ramp n.l n.m,ramp n.m n.r⟩

def Hat.cap (h : Hat) (l u : Rat) :=
  if h.up.a ≤ u ∧ l ≤ h.down.b then max 0 (h.up.height u - h.down.height l) else 0

def fits (D : Key → Node) (s b : Bool) (i : Key) :=
  decide ((s,b) = ((D i).s,(D i).b))

def classes (D : Key → Node) (s b : Bool) (ks : List Key) :=
  (ks.filter (fits D s b)).map (hat D)

abbrev Family := (List Hat × List Hat) × (List Hat × List Hat)

@[noinline] def family (D : Key → Node) : Family :=
  let row := fun s b => classes D s b (List.finRange 22)
  ((row true true,row true false),(row false true,row false false))

def line (F : Family) (s b : Bool) :=
  let row := if s then F.1 else F.2
  if b then row.1 else row.2

def sample (hs : List Hat) (l u : Rat) :=
  hs.filterMap fun h =>
    let v := h.cap l u
    if 0 < v then some (h.id,v) else none

def amounts (r : Factor) (A : Arc) (k : Word) (L : Rat) : Row Rat :=
  let e := encode L
  Vector.ofFn fun j => max 0 (rat (((factorCost r A j).prod k).prod e).b)

def mask (F : Family) (g : Base) (b : BandData) (l u : Rat) (P : Position) : Envelope :=
  let hs := line F b.k.straight b.b
  let caps := sample hs (rat P.z.a) (rat P.z.b)
  ⟨caps,P.weights,amounts (ratios P.f P.z) b.a g.ik (u-l)⟩

def pack (b : Block) : Clip :=
  let e := b.e
  let v := Basis.mk (Ticks.scaled e.weights.low) (Ticks.scaled e.weights.high)
    (e.caps.map fun k => (k.1,-Ticks.scaled (-k.2)))
    (Vector.ofFn fun j => -Ticks.scaled (-(e.mass.get j)))
  ⟨b,v,Ticks.scaled b.low,Ticks.scaled b.high,radix⟩

def retain (D : Key → Node) (r : Rates) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Family)
    (b : BandData) (l u : Rat) : List Block :=
  let x := b.shift l u
  let P := project g b.a.lon x
  if b.north then
    let z := rat P.z.a
    let e := mask F g b l u P
    let v := Forge.debit t D e p z
    let L := Beam.north l u z (rat P.z.b) (basic g)
      (Forge.toll r g pair b x P b.flag) (Forge.toll r g pair b x P (!b.flag)) v
    [L.block e l u]
  else
    let L := Forge.ridge g b x P
    let f := L.breakpoint l u
    if f < u then
      let e := if f = l then mask F g b l u P else mask F g b f u (sweepAt g b f u)
      [(L.times (Forge.toll r g pair b x P b.flag)).block e f u]
    else []

@[noinline] def stockFor (x : Desk) (p : Values) (ts : List Parcel) :=
  let t := Ticks.table p
  let s := Forge.sheets x.rates x.frame
  let F := family x.nodes
  let bs := ts.flatMap fun y => retain x.nodes x.rates x.frame p t s F y.b y.l y.u
  bs.map pack

end N18.Radial.TinyNative.Delta.Quick.Outline
