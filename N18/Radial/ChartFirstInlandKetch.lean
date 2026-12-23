import N18.Radial.ChartFirstInlandPairedRates
import N18.Radial.ChartFirstInlandTransit
import N18.Radial.ChartTinyDeltaFjord

namespace N18.Radial.TinyNative.Delta.Quick.Ketch
open N18.Radial.Fast N18.Radial.Fast.ShortProduct

def start (g : Base) (q : Rat) (b : BandData) (l u : Rat) :=
  Strata.prepare g b l (if b.north then u else q*u)

def tile (g : Base) (v : Strata.View) (y : Parcel) : Sky.Tile :=
  let b := y.b
  let x := v.x
  let P := Strata.position g v b.a.lon
  if b.north then ⟨y,x,P,⟨0,0⟩,y.l⟩ else
    let L := Fjord.ridge g b x P
    ⟨y,x,P,L,L.breakpoint y.l y.u⟩

def strip (g : Base) (q : Rat) (a : Corridor) :=
  a.spans.flatMap fun s =>
    let v := start g q ⟨a.k,a.b,a.pos,arc 0 0⟩ s.l s.u
    (arcs s.n).map fun w =>
      tile g v ⟨⟨a.k,a.b,a.pos,w⟩,s.l,s.u⟩

@[noinline] def board (d : Desk) := d.lanes.flatMap (strip d.frame (Fjord.stretch d.frame))

def slim (g : Base) (b : BandData) (P : Position) (l u : Rat) (v : Block) : Block :=
  let e := v.e
  let m := Glint.amounts (Glint.ratios P.f P.z) (Glint.tune e.weights) b.a g.ik (u-l)
  { v with e := { e with mass := Vector.ofFn fun j => min (e.mass.get j) (rat (-Ticks.scaled (-(m.get j)))) } }

def retain (q : Rat) (D : Key → Node) (r : @& PairedRates.Bundle) (g : Base) (p : Directed.Pair) (R : Inlet.Ledger)
    (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (t : Sky.Tile) : List Block :=
  let b := t.y.b
  let l := t.y.l
  let u := t.y.u
  let x := t.x
  let P := t.P
  if b.north then
    let z := rat P.z.a
    let e := Outline.mask F g b l u P
    let v := Pier.debit D e p R (Vane.longitude P) z
    let L := Fjord.north l u z (rat P.z.b) q (basic g)
      (PairedRates.toll r g pair b x P b.flag) (PairedRates.toll r g pair b x P (!b.flag)) v
    [slim g b P l u (L.block e l u)]
  else
    let f := t.f
    if f < u then
      let R := if f = l then P else sweepAt g b f (q*u)
      let w := q*(u-f)
      let e := Outline.mask F g b 0 w R
      [slim g b R 0 w ((t.L.times (PairedRates.toll r g pair b x P b.flag)).block e f u)]
    else []


@[noinline] def stock (r : @& PairedRates.Bundle) (d : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  (ts.flatMap (retain q d.nodes r d.frame p R b F)).map Outline.pack

@[noinline] def rows (s : Rat) (r : @& PairedRates.Bundle) (d : Desk) (p : Directed.Pair)
    (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  ts.map fun t => Cloud.Cache.mk (Cloud.fixed s t) (retain q d.nodes r d.frame p R b F t)

def steps (U : Cells) (a : Values) (bs : List Block) : Nat → Values → Values
  | 0,w => w
  | n+1,w => steps U a bs n
    (nextWeights U w (Cached.quotes (Cached.balances (Transit.arrange bs w) a)))

end N18.Radial.TinyNative.Delta.Quick.Ketch
