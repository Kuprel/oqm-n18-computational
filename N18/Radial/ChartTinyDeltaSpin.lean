import N18.Radial.ChartTinyDeltaOrbit
import N18.Radial.ChartTinyDeltaMidpoint

namespace N18.Radial.TinyNative.Delta


namespace Orbit

/-- Use the same cached endpoint kernel for every row in a bias band. -/
@[noinline] def assemble (D : Key → Node) (bot top : List Entry)
    (l u : Rat) (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) : Desk :=
  let d := stash D
  let m := Orbit.board d.val bot top l u
  ⟨d.val,m.read,(stash t).val,(stash c).val,g,r,gs⟩

end Orbit

end N18.Radial.TinyNative.Delta
