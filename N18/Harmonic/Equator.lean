import N18.Harmonic.Shield
/-!
# The omitted zero-reserve rows
-/
namespace N18.Harmonic
open Tiny

def equator (g : Grid) (v : String) :=
  let b := v.toUTF8
  (extended g.tilt).all fun d =>
    let w := Shield.prices b d
    indices.all fun i => reserve i != 0 || corner (w i.1) i.2 == 0
end N18.Harmonic
