import N18.Radial.ChartLatitudeMeridianStore

namespace N18.Radial.TinyNative.Delta.Meridian.Front
open Shifted Quick

def active (t : Balance.Cell × Rat) : Bool := decide (t.1.info.band.low < t.2)

def priced (a : Balance.Pair) (z : Balance.Cell) := (z,Balance.ceiling a z)

def keep (a : Balance.Pair) (zs : List Balance.Cell) :=
  zs.filter fun z => active (priced a z)

def post (v : Meter.Grid) (t : Balance.Cell × Rat) : Meter.Grid :=
  let A := t.1.info
  Meridian.collect v A.band.P (Dock.reduced A t.2)

@[noinline] def step (a : Balance.Pair) (zs : List Balance.Cell) :=
  let xs := zs.filterMap fun z =>
    let t := priced a z
    if active t then some t else none
  let v := xs.foldl post (Index.mk empty empty)
  (tabulate fun i => rat (v.get i), xs.map Prod.fst)

end N18.Radial.TinyNative.Delta.Meridian.Front
