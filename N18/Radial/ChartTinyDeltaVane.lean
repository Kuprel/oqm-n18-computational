import N18.Radial.ChartTinyDeltaFuse

namespace N18.Radial.TinyNative.Delta


namespace Vane
open N18.Radial.Fast

structure Pane where
  e : Envelope
  y : Word

def longitude (P : Position) :=
  let z := P.z.normal
  if 0 < z.a then ((P.e.prod P.num).prod z.positive).intersect Word.one.sym
  else Word.one.sym

def sheet (D : Key → Node) (g : Base) (b : BandData) (l u : Rat) :=
  let P := sweepAt g b l u
  Pane.mk (P.mask D g b l u) (longitude P)

def loss (D : Key → Node) (g : Base) (b : BandData) (l u : Rat) : List Pane :=
  let f := firstY g b l u
  if l < f then [sheet D g b l f] else []

def panels (D : Key → Node) (g : Base) (ts : List Parcel) :=
  ts.flatMap fun y => loss D g y.b y.l y.u

def mix (x a b : Rat) := ((1+x)*a+(1-x)*b)/2

def roof (y : Word) (a b : Rat) :=
  max (mix (rat y.a) a b) (mix (rat y.b) a b)

def level (U : Cells) (i : Axis) (P : Pane) (j : Fin 3) :=
  Envelope.bound (P.e.caps.map fun u =>
    (u.2,roof P.y (U i (u.1,true,j)) (U i (u.1,false,j))))

def part (U : Cells) (i : Axis) (P : Pane) :=
  2 * ((List.finRange 3).map fun j => level U i P j * P.e.mass.get j).sum

def price (U : Cells) (i : Axis) (ps : List Pane) := (ps.map (part U i)).sum

@[noinline] def matrix (D : Key → Node) (bot top : List Entry) (l u : Rat) :=
  let d := stash D
  let m := Thin.matrixCache (bot.map (Entry.patch d.val))
  let n := Thin.matrixCache (top.map (Entry.patch d.val))
  tabulate fun i => tabulate fun j => Cap.peak m.read n.read l u i j

end Vane
end N18.Radial.TinyNative.Delta
