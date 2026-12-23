import N18.Radial.ChartTinyDeltaSpray
import N18.Radial.ChartFirstInlandYard
import N18.Radial.ChartTinyDeltaBarge
import N18.Radial.ChartFirstInlandQuay

namespace N18.Radial.TinyNative.Delta.Tug
open Quick

@[noinline] def layers (r : @& PairedRates.Bundle) (d : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :=
  let F := Punt.family (Outline.family d.nodes)
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  ts.map fun t => Spray.Layer.mk t (Yard.retain q d.nodes r d.frame p R b F t)

end N18.Radial.TinyNative.Delta.Tug
