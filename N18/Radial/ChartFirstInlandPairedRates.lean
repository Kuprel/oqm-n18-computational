import N18.Radial.ChartFirstInlandTogether
import N18.Radial.ChartFirstInlandQuotes

namespace N18.Radial.TinyNative.Delta.Quick.PairedRates
open N18.Radial.Fast N18.Radial.Fast.ShortProduct

structure Shelf where
  base : Together.Shelf
  lat : Together.Shelf
  axis : Together.Shelf

def pair (p q : TinyNative.Slopes) : Shelf :=
  ⟨Together.shelf p.base q.base,Together.shelf p.lat q.lat,Together.shelf p.axis q.axis⟩

structure Bundle where
  axis : Shelf
  zero : Shelf
  half : Shelf
  outer : Shelf

def pick (P : @& Bundle) : Kind → Shelf
  | .axis => P.axis
  | .zero => P.zero
  | .half => P.half
  | .outer => P.outer

@[noinline] def prepare (r : Rates) : Bundle :=
  ⟨pair r.p.axis r.q.axis,pair r.p.zero r.q.zero,
    pair r.p.half r.q.half,pair r.p.outer r.q.outer⟩

def read (p : @& Shelf) (k : Kind) (s : @& Scan) (z u e : Word) :=
  let a := Together.query p.base s
  let b := Together.query p.lat s
  if k.straight then
    let c := Together.query p.axis s
    (Fused.acc (a.1.subB (Bolt.mul z b.1)) u c.1,
     Fused.acc (a.2.subB (Bolt.mul z b.2)) u c.2)
  else
    let m := Bolt.mul e z
    let v := Fused.acc a.1 m b.1
    let w := Fused.acc a.2 m b.2
    if k = .half then (v.oppB,w.oppB) else (v,w)

def mix (r : @& Bundle) (d : Forge.Settings) (k : Kind) (x z e : Word) :=
  let s := Fused.scan (if k.straight then (Bolt.mul e x).intersect Word.one.sym else x)
  let v := read (pick r k) k s z d.u e
  (Quotes.blend d.low v.2 v.1).hull (Quotes.blend d.high v.2 v.1)

def quote (r : @& Bundle) (g : Base) (pair : Forge.Settings × Forge.Settings) (b : BandData)
    (x z : Word) (e a : Bool) : Rat :=
  let d := if a then pair.1 else pair.2
  let v := Word.one.flip e
  let X := (Bolt.mul (Fused.acc x (Bolt.mul v g.c) z) d.i).intersect Word.one.sym
  rat (mix r d b.k X z v).a

def toll (r : @& Bundle) (g : Base) (pair : Forge.Settings × Forge.Settings) (b : BandData)
    (x : Word) (P : Position) (e : Bool) : Rat :=
  let ask := quote r g pair b x P.z e
  max 0 (if 0 < P.e.a then ask e else if P.e.b < 0 then ask (!e)
    else min (ask e) (ask (!e)))

open Strata

def retain (D : Key → Node) (r : @& Bundle) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (q : Word) (s : View) (b : BandData) (l u : Rat) : List Block :=
  let x := s.x
  let P := position g s b.a.lon
  if b.north then
    let z := rat P.z.a
    let e := Outline.mask F g b l u P
    let v := Forge.debit t D e p z
    let L := Beam.north l u z (rat P.z.b) (basic g)
      (toll r g pair b x P b.flag) (toll r g pair b x P (!b.flag)) v
    [L.block e l u]
  else
    let L := Fees.ridge g q b x P
    let f := L.breakpoint l u
    if f < u then
      let e := if f = l then Outline.mask F g b l u P else Outline.mask F g b f u (sweepAt g b f u)
      [(L.times (toll r g pair b x P b.flag)).block e f u]
    else []

def partition (D : Key → Node) (r : @& Bundle) (g : Base) (p : Values)
    (t : Ticks.Table) (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (q : Word) (a : Corridor) :=
  a.spans.flatMap fun s =>
    let h := Strata.prepare g ⟨a.k,a.b,a.pos,arc 0 0⟩ s.l s.u
    (arcs s.n).flatMap fun w =>
      retain D r g p t pair F q h ⟨a.k,a.b,a.pos,w⟩ s.l s.u

@[noinline] def stock (r : @& Bundle) (x : Desk) (p : Values) :=
  let t := Ticks.table p
  let s := Forge.sheets x.rates x.frame
  let F := Outline.family x.nodes
  let q := Fees.fixed x.frame
  let bs := x.lanes.flatMap (partition x.nodes r x.frame p t s F q)
  bs.map Outline.pack

end N18.Radial.TinyNative.Delta.Quick.PairedRates
