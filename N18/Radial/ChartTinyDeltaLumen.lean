import N18.Radial.ChartTinyDeltaGlint

namespace N18.Radial.TinyNative.Delta


namespace Lumen
open Directed Quick

def update (g : Base) (b : BandData) (l u : Rat) (e : Envelope) : Envelope :=
  let P := sweepAt g b l u
  let m := Glint.amounts (Glint.ratios P.f P.z) (Glint.tune P.weights) b.a g.ik (u-l)
  { e with mass := Vector.ofFn fun j => min (e.mass.get j) (rat (Quick.up (m.get j))) }

def replace (g : Base) (b : BandData) (l u : Rat) (v : Block) :=
  { v with e := update g b l u v.e }

def slim (g : Base) (b : BandData) (l u : Rat) (vs : List Block) :=
  vs.map (replace g b (firstY g b l u) u)

def retainAt (D : Key → Node) (r : Rates) (g : Base) (p : Pair)
    (b : BandData) (l u : Rat) :=
  slim g b l u (Directed.retainAt D r g p b l u)

def retained (D : Key → Node) (r : Rates) (g : Base) (p : Pair) (gs : List Corridor) :=
  (gs.flatMap Corridor.parcels).flatMap fun y => retainAt D r g p y.b y.l y.u

@[noinline] def stock (x : Desk) (p : Pair) (ts : List Parcel) :=
  let F := Outline.family x.nodes
  let s := Forge.sheets x.rates x.frame
  (ts.flatMap fun y => slim x.frame y.b y.l y.u
    (Breeze.retain x.nodes x.rates x.frame p s F y.b y.l y.u)).map Outline.pack

end Lumen

end N18.Radial.TinyNative.Delta
