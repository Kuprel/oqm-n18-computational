import N18.Radial.ChartFirstInlandThinProof
import N18.Radial.ChartTinyDeltaWind

namespace N18.Radial.TinyNative.Thin
open Delta

/-- A signed charge needs the full unmodified raw matrix. The two
orientation-independent bounds need only the unsigned 66×66 entries. -/
def wind (D : Key → Node) (bot top : List Entry) (l u : Rat)
    (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) : Directed.Wind :=
  let d := stash D
  let m := matrixCache (bot.map (Entry.patch d.val))
  let n := matrixCache (top.map (Entry.patch d.val))
  let a := Directed.rawClip m.read n.read l u
  let b := hull (point m.read n.read l) (point m.read n.read u)
  let e := arc m.read n.read l u
  ⟨a.read,b.read,⟨d.val,e.read,(stash t).val,(stash c).val,g,r,gs⟩⟩

theorem wind_eq (D : Key → Node) (bot top : List Entry) (l u : Rat)
    (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) :
    wind D bot top l u t c g r gs = Directed.wind D bot top l u t c g r gs := by
  simp only [wind,matrixCache_eq,point_eq,hull_eq,arc_eq,Directed.wind]

end N18.Radial.TinyNative.Thin
