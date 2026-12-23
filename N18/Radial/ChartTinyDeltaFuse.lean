import N18.Radial.ChartTinyDeltaSpin
import N18.Radial.ChartFirstInlandThin

namespace N18.Radial.TinyNative.Delta

/-- Assemble a row prototype with the sparse orientation-averaged board. -/
@[noinline] def fused (D : Key → Node) (bot top : List Entry)
    (l u : Rat) (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) : Desk :=
  Thin.spin D bot top l u t c g r gs

end N18.Radial.TinyNative.Delta
