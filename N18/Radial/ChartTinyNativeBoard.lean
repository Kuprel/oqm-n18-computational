import N18.Radial.ChartTinyNativeArc

namespace N18.Radial.TinyNative.Cap

def swap (i : Axis) : Axis := (i.1,!i.2.1,i.2.2)

def all (g : Axis → Bool) :=
  (List.finRange 22).all fun i =>
    [true,false].all fun b => (List.finRange 3).all fun j => g (i,b,j)

def allowed (D : Key → Node) (U : Cells) :=
  all fun i => all fun j =>
    decide (U i j = U j i ∧ U i (swap j) = U i j ∧
      (9 ≤ j.1.val → U i j ≤ 200*(if i.1.val < 9 then (D i.1).m else 0)))

def chord (r a b : Rat) := (1-r)*a+r*b

def peak (U V : Cells) (l u : Rat) (i j : Axis) :=
  let a := U i j
  let b := V i j
  max (chord l a b) (chord u a b)

@[noinline] def clip (U V : Cells) (l u : Rat) :=
  tabulate fun i => tabulate fun j =>
    max (peak U V l u i j) (peak U V l u i (swap j))

@[noinline] def board (D : Key → Node) (base top : List Entry) (l u : Rat) :=
  let d := stash D
  let m := matrixCache (base.map (Entry.patch d.val))
  let n := matrixCache (top.map (Entry.patch d.val))
  clip m.read n.read l u

def peel (t : Vec) (U : Cells) : Nat → List (List Tile) → List (List Tile)
  | 0,bs => bs
  | n+1,bs =>
    let w := ceiling t U (cap bs.flatten).val
    let ss := bs.map fun es => prune es w.val
    peel t U n ss

def lump (ps : List Vec) := stash fun i => (ps.map (fun p => p i)).sum

def total (p : Vec) (bs : List (List Tile)) := lump (bs.map fun es => (weights p es).val)

def finish (U : Cells) (p : Vec) (bs : List (List Tile)) :=
  let r := total p bs
  let w := prices U r.val
  bs.all (fun es =>
    let q := weights p es
    verify p q.val es) &&
    (List.finRange 22).all (fun i => decide (0 < p i ∧ 0 < r.val i ∧ w.val i ≤ p i))

def check (D : Key → Node) (base top : List Entry) (l u : Rat)
    (G : Guide) (P Q : Book) (bs : List Arc) (t p : Vec) (n : Nat) :=
  let d := stash D
  let U := board d.val base top l u
  allowed d.val U.read &&
    finish U.read (stash p).val (peel (stash t).val U.read n (build d.val G P Q bs))

end N18.Radial.TinyNative.Cap
