import N18.Radial.ChartTinyNativeBoard

namespace N18.Radial.TinyNative.Delta


namespace Orbit

def share (i j : Axis) := ((i.2.2.val:Rat)+j.2.2.val)/4

def adjust (a b : Rat) (i j : Axis) :=
  (a+b)/2 + max (a-b) (b-a)/2 * share i j

def value (U V : Cells) (r : Rat) (i j : Axis) :=
  let x := (i.1,true,i.2.2)
  let y := (j.1,true,j.2.2)
  let z := (j.1,false,j.2.2)
  adjust (Cap.chord r (U x y) (V x y)) (Cap.chord r (U x z) (V x z)) i j

@[noinline] def clip (U V : Cells) (l u : Rat) :=
  tabulate fun i => tabulate fun j => max (value U V l i j) (value U V u i j)

@[noinline] def board (D : Key → Node) (base top : List Entry) (l u : Rat) :=
  let d := stash D
  let m := matrixCache (base.map (Entry.patch d.val))
  let n := matrixCache (top.map (Entry.patch d.val))
  clip m.read n.read l u

end Orbit
end N18.Radial.TinyNative.Delta
