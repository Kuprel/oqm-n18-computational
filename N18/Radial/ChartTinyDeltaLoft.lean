import N18.Radial.ChartTinyDeltaSpray
import N18.Radial.ChartFirstInlandYard
import N18.Radial.ChartTinyDeltaBarge
import N18.Radial.ChartFirstInlandQuay

import N18.Radial.ChartTinyDeltaTug

namespace N18.Radial.TinyNative.Delta.Loft
open Quick


def retain (q : Rat) (D : Key → Node) (r : @& PairedRates.Bundle) (g : Base) (p : Directed.Pair) (R : Inlet.Ledger)
    (pair : Forge.Settings × Forge.Settings) (F : Punt.Family)
    (t : Sky.Tile) : List Block :=
  let b := t.y.b
  let l := t.y.l
  let u := t.y.u
  let x := t.x
  let P := t.P
  if b.north then
    let z := Punt.value P.z.a
    let e := Yard.mask F g b l u P
    let v := Pier.debit D e p R (Vane.longitude P) z
    let L := Yard.north l u z (Punt.value P.z.b) 1 (basic g)
      (PairedRates.toll r g pair b x P b.flag) (PairedRates.toll r g pair b x P (!b.flag)) v
    [L.block e l u]
  else
    let f := t.f
    if f < u then
      let R := if f = l then P else sweepAt g b f (q*u)
      let w := u-f
      let e := Yard.mask F g b 0 w R
      [(t.L.times (PairedRates.toll r g pair b x P b.flag)).block e f u]
    else []


@[noinline] def layers (r : @& PairedRates.Bundle) (d : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :=
  let F := Punt.family (Outline.family d.nodes)
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  ts.map fun t => Spray.Layer.mk t (retain q d.nodes r d.frame p R b F t)

end N18.Radial.TinyNative.Delta.Loft
