import N18.Radial.ChartTinyDeltaSurf
import N18.Radial.ChartFirstInlandPassage

namespace N18.Radial.TinyNative.Delta

namespace Spray
open Quick

structure Layer where
  site : Sky.Tile
  blocks : List Block

@[noinline] def layers (d : Desk) (p : Directed.Pair) (ts : List Sky.Tile) :=
  let F := Outline.family d.nodes
  let b := Forge.sheets d.rates d.frame
  let R := Inlet.ledger p
  let q := Fjord.stretch d.frame
  ts.map fun t => Layer.mk t (Fjord.retain q d.nodes d.rates d.frame p R b F t)

@[noinline] def view (s : Rat) (xs : List Layer) : List Cloud.Cache :=
  xs.map fun l => Cloud.Cache.mk (Cloud.fixed s l.site) l.blocks

def aim (x : Directed.Wind) (s : Rat) := Shore.board s x.desk.nodes x.raw x.desk.kernel

@[noinline] def peel (x : Desk) (j : Nat) (bs : List Clip) :=
  Passage.retainedClips x j bs

end Spray

end N18.Radial.TinyNative.Delta
