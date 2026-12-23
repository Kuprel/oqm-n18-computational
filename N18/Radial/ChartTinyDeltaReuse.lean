import N18.Radial.ChartTinyDeltaSweep

namespace N18.Radial.TinyNative.Delta

namespace Reuse
open Rank

def initial (cs : List Control) : List Event → List Control × List Control
  | [] => ([],[])
  | e::es =>
    if e.p = 0 then initial (cs.drop 2) es
    else ((cs.drop 1).take 1,cs.drop 2)

def packet (w d c : Rat) (js : List Event) (v : Int) : Curve.Data :=
  let y := Reserve.relief c
  let a := (w*scale).floor
  let t := -(-d*scale).floor
  let cs := Rank.ledger a t y js 0 0 0 0
  let r := initial cs js
  ⟨⟨decide (0 < v),cs⟩,r.1,r.2⟩

@[noinline] def tables (e : Cached.Bookings) (f : Shelf Int) (w D c : Values) :=
  create fun i => packet (entry w i) (entry D i) (entry c i) (entry e i) (entry f i)

end Reuse
end N18.Radial.TinyNative.Delta
