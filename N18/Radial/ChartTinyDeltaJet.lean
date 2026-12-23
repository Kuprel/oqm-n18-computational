import N18.Radial.ChartTinyDeltaPier
import N18.Radial.ChartFirstInlandQuotes

namespace N18.Radial.TinyNative.Delta

namespace Jet
open Directed Quick

def retain (D : Key → Node) (r : Rates) (g : Base) (p : Pair) (R : Inlet.Ledger)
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
    let L := Beam.north l u z (rat P.z.b) (basic g)
      (Quotes.toll r g pair b x P b.flag) (Quotes.toll r g pair b x P (!b.flag)) v
    [Sky.slim g b P l u (L.block e l u)]
  else
    let f := t.f
    if f < u then
      let R := if f = l then P else sweepAt g b f u
      let e := Outline.mask F g b f u R
      [Sky.slim g b R f u ((t.L.times (Quotes.toll r g pair b x P b.flag)).block e f u)]
    else []


open Cloud

@[noinline] def rows (s : Rat) (d : Desk) (p : Pair) (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  ts.map fun t => Cache.mk (Cloud.fixed s t) (retain d.nodes d.rates d.frame p R b F t)

def check (s : Rat) (x : Wind) (a : Values) (j n : Nat) (qs : List Prism.Profile) :=
  let d := x.desk
  let ts := precompute d
  let bs := Sky.board d.frame ts
  let U := (Foam.board s d.nodes x.raw d.kernel).read
  let p := (Port.front x bs).funded (contract U a)
  let rs := rows s d p bs
  let vs := stock rs
  let y := Upfront.late (contract U a)
  let zs := Bounds.retainedClips d j vs
  let ys := Sail.trim y (zs.map Clip.decode)
  Cap.allowed d.nodes x.full && d.allowed && Cap.allowed d.nodes U &&
    every (fun i => decide (0 ≤ entry a i)) && p.check && vs.all Quick.Clip.ok &&
    tested d rs zs && checkBlocks ys && qs.any (Prism.test U d.t a ys n)

end Jet

end N18.Radial.TinyNative.Delta
