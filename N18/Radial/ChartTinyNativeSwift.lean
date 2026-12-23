import N18.Radial.ChartTinyNativeLimit

namespace N18.Radial.TinyNative.Swift
open Wing (Block)

@[noinline] def capacity (es : List Tile) : Vector Rat 22 :=
  Vector.ofFn fun i => (es.map (fun e => e.mass i)).sum

def stock (c : Vec) (bs : List (List Block)) :=
  let h := capacity (bs.flatten.map Block.e)
  stash fun i => min (c i) (h.get i)

def sweep (t : Vec) (U : Cells) (c : Vec) : Nat → List (List Block) → List (List Block)
  | 0,bs => bs
  | n+1,bs =>
    let h := stock c bs
    let w := ceiling t U h.val
    sweep t U c n (Wing.trim w.val bs)

@[noinline] def score (c : Vec) (es : List Block) : Vector Rat 22 :=
  let js := Wing.plan es
  Vector.ofFn fun i => Wing.ask i (c i) 0 0 js

@[noinline] def total (c : Vec) (bs : List (List Block)) : Vector Rat 22 :=
  let ws := bs.map (score c)
  Vector.ofFn fun i => (ws.map (fun w => w.get i)).sum

def amounts (c p : Vec) (bs : List (List Block)) :=
  let w := total c bs
  stash fun i => p i * w.get i

def finishTest (U : Cells) (p c : Vec) (bs : List (List Block)) :=
  let r := amounts c p bs
  let f := prices U r.val
  bs.all (Wing.verify c) &&
    (List.finRange 22).all fun i => decide (0 < p i ∧ 0 < r.val i ∧ f.val i ≤ p i)

def check (D : Key → Node) (base top : List Entry) (l u : Rat) (G : Cap.Guide) (P Q : Book)
    (bs : List Cap.Arc) (t c p : Vec) (n : Nat) :=
  let d := stash D
  let U := Cap.board d.val base top l u
  let h := stash c
  Wing.allowed d.val U.read && finishTest U.read (stash p).val h.val
    (sweep (stash t).val U.read h.val n (Wing.build d.val G P Q bs))

end N18.Radial.TinyNative.Swift
