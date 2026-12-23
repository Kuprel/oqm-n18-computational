import N18.Radial.ChartTinyDeltaPaired
import N18.Radial.ChartTinyDeltaOrbit

namespace N18.Radial.TinyNative.Thin

/-- Nonmatching patches contribute the zero coefficient. -/
def scan (i j : Key) : List Patch → Coeff
  | [] => Coeff.zero
  | q::qs =>
    if i = q.left ∧ j = q.right then q.c.plus (scan i j qs)
    else scan i j qs

@[noinline] def rows (ps : List Patch) : Vector (Vector Coeff 22) 22 :=
  Vector.ofFn fun i => Vector.ofFn fun j => (scan i j ps).plus (scan j i ps)

@[noinline] def matrixCache (ps : List Patch) : Index (Index Rat) :=
  let a := rows ps
  tabulate fun i => tabulate fun j => ((a.get i.1).get j.1).apply i.2 j.2

/-- A sign-independent table only requires one copy of each of the 66 entries. -/
@[noinline] def half {α : Type} (f : Axis → α) : Index α :=
  let v := Vector.ofFn fun i : Key => Vector.ofFn fun j : Fin 3 => f (i,true,j)
  ⟨v,v⟩

abbrev Mat := Index (Index Rat)

@[noinline] def point (U V : Cells) (r : Rat) : Mat :=
  half fun i => half fun j =>
    max (Cap.chord r (U i j) (V i j))
      (Cap.chord r (U i (Cap.swap j)) (V i (Cap.swap j)))

@[noinline] def hull (L R : Mat) : Mat :=
  half fun i => half fun j => max (L.read i j) (R.read i j)

@[noinline] def trio (D : Key → Node) (base top : List Entry) (l u : Rat) :=
  let d := stash D
  let m := matrixCache (base.map (Entry.patch d.val))
  let n := matrixCache (top.map (Entry.patch d.val))
  let a := point m.read n.read l
  let b := point m.read n.read u
  Delta.Paired.Bounds.mk (hull a b) a b

@[noinline] def board (D : Key → Node) (base top : List Entry) (l u : Rat) :=
  (trio D base top l u).full

@[noinline] def arc (U V : Cells) (l u : Rat) : Mat :=
  half fun i => half fun j => max (Delta.Orbit.value U V l i j) (Delta.Orbit.value U V u i j)

@[noinline] def orbit (D : Key → Node) (base top : List Entry) (l u : Rat) :=
  let d := stash D
  let m := matrixCache (base.map (Entry.patch d.val))
  let n := matrixCache (top.map (Entry.patch d.val))
  arc m.read n.read l u

open Delta

@[noinline] def assemble (D : Key → Node) (bot top : List Entry)
    (l u : Rat) (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) : Desk :=
  let d := stash D
  let m := board d.val bot top l u
  ⟨d.val,m.read,(stash t).val,(stash c).val,g,r,gs⟩

@[noinline] def spin (D : Key → Node) (bot top : List Entry)
    (l u : Rat) (t c : Vec) (g : Base) (r : Rates) (gs : List Corridor) : Desk :=
  let d := stash D
  let m := orbit d.val bot top l u
  ⟨d.val,m.read,(stash t).val,(stash c).val,g,r,gs⟩

end N18.Radial.TinyNative.Thin
