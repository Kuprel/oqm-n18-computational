import N18.Radial.ChartTinyDeltaDirected

namespace N18.Radial.TinyNative.Delta


namespace Directed

def retainAt (D : Key → Node) (r : Rates) (g : Base) (p : Pair)
    (b : BandData) (l u : Rat) :=
  retain D r g (p.rate (Vane.longitude (sweepAt g b l u))) b l u

def retained (D : Key → Node) (r : Rates) (g : Base) (p : Pair) (gs : List Corridor) :=
  (gs.flatMap Corridor.parcels).flatMap fun y => retainAt D r g p y.b y.l y.u

end Directed
end N18.Radial.TinyNative.Delta
