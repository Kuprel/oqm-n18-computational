import N18.Radial.ChartTinyFocusBounds

namespace N18.Radial.TinyNative.Delta.Shifted
open N18.Radial.Fast

/-- A rotation with an optional known choice of folded hemisphere. -/
def capture (h w ε f lon : Word) (e : Option Bool) : Position :=
  let r := f.clamp
  let v := r.normal.prod lon
  let z := (h.prod r).add (w.prod v)
  let x := ε.prod ((w.prod r).sub (h.prod v))
  let E := match e with
    | none => fold z
    | some b => Word.one.flip b
  ⟨r,(E.prod z).clamp,E,x,v,z⟩

def rectangle (D : Key → Node) (s b : Bool) (P : Position) : Vane.Pane :=
  let v := stash (crest D s b (rat P.z.a) (rat P.z.b))
  ⟨make v.val P.weights (Vector.replicate 3 0),Vane.longitude P⟩

end N18.Radial.TinyNative.Delta.Shifted
