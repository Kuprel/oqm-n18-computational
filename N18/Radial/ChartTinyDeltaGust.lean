import N18.Radial.ChartTinyDeltaSpray
import N18.Radial.ChartFirstInlandMast
import N18.Radial.ChartFirstInlandQuay

namespace N18.Radial.TinyNative.Delta.Gust
open Quick

@[noinline] def layers (r : @& PairedRates.Bundle) (d : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  ts.map fun t => Spray.Layer.mk t (Mast.retain q d.nodes r d.frame p R b F t)

end N18.Radial.TinyNative.Delta.Gust
