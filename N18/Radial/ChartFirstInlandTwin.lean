import N18.Radial.ChartFirstInlandThin
import N18.Radial.ChartTinyDeltaWind
import N18.Radial.ChartFirstInlandMark

namespace N18.Radial.TinyNative.Twin
open Delta

/-- The signed peak and both orbit values use the same four interpolants. -/
structure Couple where
  same : Rat
  other : Rat
  left : Rat
  right : Rat

abbrev Store := Index (Index Couple)

def chord (r a b : Rat) := if a = b then a else Cap.chord r a b

def adjust (a b : Rat) (i j : Axis) :=
  if a = b then a else Orbit.adjust a b i j

def cell (U V : Cells) (l u : Rat) (i j : Axis) : Couple :=
  let x := (i.1,true,i.2.2)
  let y := (j.1,true,j.2.2)
  let z := (j.1,false,j.2.2)
  let a := U x y
  let b := V x y
  let c := U x z
  let d := V x z
  let p := chord l a b
  let q := chord u a b
  let r := chord l c d
  let s := chord u c d
  ⟨max p q,max r s,adjust p r i j,adjust q s i j⟩

/-- The nine basis products reduce to four values on Fin 3. -/
def applyCoeff (c : Coeff) (i j : Slot) :=
  let z := if i.1 = j.1 then c.same else c.diff
  if c.linear = 0 ∧ c.square = 0 then z else
    let x := i.2.val
    let y := j.2.val
    if x = 1 ∨ y = 1 then
      if x = y then z+c.linear+c.square*6 else z+c.linear
    else if x = y then z else z+c.linear*2+c.square*4

def lookup (m : Vector (Vector Coeff 22) 22) : Cells :=
  fun i j => applyCoeff ((m.get i.1).get j.1) i.2 j.2

@[noinline] def store (a b : List Patch) (l u : Rat) : Store :=
  let A := Thin.rows a
  let B := Thin.rows b
  Thin.half fun i => Thin.half fun j => cell (lookup A) (lookup B) l u i j

@[noinline] def signed (s : Store) :=
  tabulate fun i => tabulate fun j =>
    let p := (s.get i).get j
    if i.2.1 = j.2.1 then p.same else p.other

@[noinline] def full (s : Store) :=
  Thin.half fun i => Thin.half fun j =>
    let p := (s.get i).get j
    max p.same p.other

@[noinline] def pair (s : Store) : Paired.Bounds :=
  let a := Thin.half fun i => Thin.half fun j => ((s.get i).get j).left
  let b := Thin.half fun i => Thin.half fun j => ((s.get i).get j).right
  ⟨Thin.hull a b,a,b⟩

def plot (D : Key → Node) (bot top : List Entry) (l u : Rat) :=
  let d := stash D
  store (bot.map (Entry.patch d.val)) (top.map (Entry.patch d.val)) l u

@[noinline] def combined (D : Key → Node) (bot top : List Entry) (l u : Rat)
    (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) : Directed.Wind × Paired.Bounds :=
  let s := plot D bot top l u
  let m := pair s
  (⟨(signed s).read,(full s).read,⟨(stash D).val,m.full.read,(stash t).val,
    (stash c).val,g,r,gs⟩⟩,m)

def wind (D : Key → Node) (bot top : List Entry) (l u : Rat)
    (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) :=
  (combined D bot top l u t c g r gs).1

end N18.Radial.TinyNative.Twin
