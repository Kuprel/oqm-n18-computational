import N18.Radial.ChartTinyDeltaShade

namespace N18.Radial.TinyNative.Delta.Sky
open Directed Quick

structure Tile where
  y : Parcel
  x : Fast.Word
  P : Position
  L : Beam
  f : Rat

def tile (g : Base) (y : Parcel) : Tile :=
  let b := y.b
  let x := b.shift y.l y.u
  let P := project g b.a.lon x
  if b.north then ⟨y,x,P,⟨0,0⟩,y.l⟩ else
    let L := Forge.ridge g b x P
    ⟨y,x,P,L,L.breakpoint y.l y.u⟩

@[noinline] def board (g : Base) (ts : List Parcel) := ts.map (tile g)

def slim (g : Base) (b : BandData) (P : Position) (l u : Rat) (v : Block) : Block :=
  let e := v.e
  let m := Glint.amounts (Glint.ratios P.f P.z) (Glint.tune e.weights) b.a g.ik (u-l)
  { v with e := { e with mass := Vector.ofFn fun j => min (e.mass.get j) (rat (Quick.up (m.get j))) } }

def retain (D : Key → Node) (r : Rates) (g : Base) (p : Pair)
    (pair : Forge.Settings × Forge.Settings) (F : Outline.Family)
    (t : Tile) : List Block :=
  let b := t.y.b
  let l := t.y.l
  let u := t.y.u
  let x := t.x
  let P := t.P
  if b.north then
    let z := rat P.z.a
    let e := Outline.mask F g b l u P
    let v := Breeze.debit D e p (Vane.longitude P) z
    let L := Beam.north l u z (rat P.z.b) (basic g)
      (Forge.toll r g pair b x P b.flag) (Forge.toll r g pair b x P (!b.flag)) v
    [slim g b P l u (L.block e l u)]
  else
    let f := t.f
    if f < u then
      let R := if f = l then P else sweepAt g b f u
      let e := Outline.mask F g b f u R
      [slim g b R f u ((t.L.times (Forge.toll r g pair b x P b.flag)).block e f u)]
    else []

@[noinline] def finish (x : Desk) (p : Pair) (ts : List Tile) :=
  let F := Outline.family x.nodes
  let s := Forge.sheets x.rates x.frame
  (ts.flatMap (retain x.nodes x.rates x.frame p s F)).map Outline.pack

@[noinline] def stock (x : Desk) (p : Pair) (ts : List Parcel) :=
  finish x p (board x.frame ts)

def sheet (F : Outline.Family) (g : Base) (b : BandData) (l u : Rat) (P : Position) :=
  let w := P.weights
  let caps := Outline.sample (Outline.line F b.k.straight b.b) (rat P.z.a) (rat P.z.b)
  let a := Glint.amounts (Glint.ratios P.f P.z) (Glint.tune w) b.a g.ik (u-l)
  let m := Outline.amounts Shade.flat b.a g.ik (u-l)
  let e : Envelope := ⟨caps,w,Vector.ofFn fun j => min (a.get j) (m.get j)⟩
  Vane.Pane.mk e (Vane.longitude P)

def loss (F : Outline.Family) (g : Base) (t : Tile) :=
  if t.y.l < t.f then
    let P := if t.f = t.y.u then t.P else sweepAt g t.y.b t.y.l t.f
    [sheet F g t.y.b t.y.l t.f P]
  else []

@[noinline] def prepare (x : Wind) (ts : List Tile) :=
  let F := Outline.family x.desk.nodes
  Shade.prepare x.raw (ts.flatMap (loss F x.desk.frame))

@[noinline] def prepay (x : Wind) (ts : List Parcel) :=
  prepare x (board x.desk.frame ts)

end N18.Radial.TinyNative.Delta.Sky
