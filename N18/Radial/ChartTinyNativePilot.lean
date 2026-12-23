import N18.Radial.ChartTinyNativeRidge

namespace N18.Radial.TinyNative.Ridge
open Wing (Block)
open Cap (Arc)

abbrev Point := Vector Nat 22
abbrev Orbit := Vector Point 22

def coeff (U : Cells) (w : Vec) (v : Vector Rat 22) (i j : Key) :=
  let a := best fun x => bySlot fun y => U (i,x) (j,y) * weight y
  (a * v.get j / w i * 1000000000000).floor.toNat

@[noinline] def buildMatrix (U : Cells) (w : Vec) (v : Vector Rat 22) : Orbit :=
  Vector.ofFn fun i => Vector.ofFn fun j => coeff U w v i j

def step (A : Orbit) (x : Point) :=
  let y : Point := Vector.ofFn fun i =>
    ((List.finRange 22).map (fun j => (A.get i).get j * x.get j)).sum
  let b := y.toArray.foldl max 1
  Vector.ofFn fun i => max 1 ((x.get i + 4*((y.get i)*1000000000000/b))/5)

def iterate (A : Orbit) : Nat → Point → Point
  | 0,x => x
  | n+1,x => iterate A n (step A x)

def pricesFor (U : Cells) (w c : Vec) (bs : List (List Block)) : Box Vec :=
  let b := changeScale w bs
  let v := Swift.total c b
  let A := buildMatrix U w v
  let p := iterate A 300 (Vector.replicate 22 1000000000000)
  stash fun i => (p.get i:Rat)/1000000000000

def pilot (D : Key → Node) (base top : List Entry) (l u : Rat) (G : Guide) (P Q : Book)
    (bs : List Arc) (t c w : Vec) (n : Nat) :=
  let d := stash D
  let U := Cap.board d.val base top l u
  let h := stash c
  let g := stash w
  let e := Swift.sweep (stash t).val U.read h.val n (build d.val G P Q bs)
  let p := pricesFor U.read g.val h.val e
  Wing.allowed d.val U.read && finishTest U.read p.val g.val h.val e


def diagnose (D : Key → Node) (base top : List Entry) (l u : Rat) (G : Guide) (P Q : Book)
    (bs : List Arc) (t c w : Vec) (n : Nat) :=
  let d := stash D
  let U := Cap.board d.val base top l u
  let h := stash c
  let g := stash w
  let e := Swift.sweep (stash t).val U.read h.val n (build d.val G P Q bs)
  let p := pricesFor U.read g.val h.val e
  let v := Swift.total h.val (changeScale g.val e)
  let r := stash fun i => p.val i * v.get i
  let f := prices U.read r.val
  let rows := (List.finRange 22).map fun i =>
    ((100000000*p.val i).floor,(1000000*f.val i/(p.val i*g.val i)).floor,(1000000000*v.get i).floor)
  (Wing.allowed d.val U.read,e.map List.length,rows)

end N18.Radial.TinyNative.Ridge
