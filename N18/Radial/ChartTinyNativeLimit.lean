import N18.Radial.ChartTinyNativeWing

namespace N18.Radial.TinyNative.Wing

def center (v p : Vec) :=
  ((List.finRange 22).map fun k => if 0 < v k then p k else 2).foldr min 2

def value (v p : Vec) :=
  let c := center v p
  c + dot v (fun i => max 0 (p i - c))

def drop (p : Vec) (b : Block) := decide (value b.peak p < b.e.low)
def trim (p : Vec) (bs : List (List Block)) :=
  bs.map fun es => es.filter fun b => !drop p b

def stock (c : Vec) (bs : List (List Block)) :=
  let h := cap (bs.flatten.map Block.e)
  stash fun i => min (c i) (h.val i)

def sweep (t : Vec) (U : Cells) (c : Vec) : Nat → List (List Block) → List (List Block)
  | 0,bs => bs
  | n+1,bs =>
    let h := stock c bs
    let w := ceiling t U h.val
    sweep t U c n (trim w.val bs)

def run : Rat → List Pass → Bool
  | _,[] => true
  | q,j::js => decide (q ≤ j.a ∧ 0 ≤ j.a ∧ j.a ≤ j.b ∧ j.a ≤ j.e.low ∧ j.b ≤ j.e.high) &&
    run j.b js

def inspect (i : Key) (c r : Rat) : Rat → Rat → List Pass → Bool
  | m,b,[] => decide (m^2 ≤ r*b)
  | m,b,j::js => decide (m^2 ≤ r*b) &&
     (decide (c ≤ m) || (decide (m*(m+j.mass i) ≤ r*(b+j.a*j.mass i)) &&
        inspect i c r (m+j.mass i) (b+j.fee i) js))

def ask (i : Key) (c : Rat) : Rat → Rat → List Pass → Rat
  | m,b,[] => max (1/1000000000000) (m^2/b)
  | m,b,j::js => if c ≤ m then max (1/1000000000000) (m^2/b)
    else max (max (m^2/b) (m*(m+j.mass i)/(b+j.a*j.mass i)))
      (ask i c (m+j.mass i) (b+j.fee i) js)

def arrange : List Tile → List Pass
  | [] => []
  | e::es =>
    let ps := arrange es
    let b := min e.high ((ps.head?.map Pass.a).getD 100)
    ⟨e,min b e.low,b⟩ :: ps

def plan (es : List Block) := arrange (es.map Block.e)
def weights (c : Vec) (es : List Block) :=
  let js := plan es
  stash fun i => ask i (c i) 0 0 js

def verify (c : Vec) (es : List Block) :=
  let js := plan es
  let r := weights c es
  run 0 js && (List.finRange 22).all fun i =>
    decide (0 < r.val i) && inspect i (c i) (r.val i) 0 0 js

def total (c : Vec) (bs : List (List Block)) := Cap.lump (bs.map fun es => (weights c es).val)
def amounts (c p : Vec) (bs : List (List Block)) :=
  let w := total c bs
  stash fun i => p i * w.val i

def finishTest (U : Cells) (p c : Vec) (bs : List (List Block)) :=
  let r := amounts c p bs
  let f := prices U r.val
  bs.all (verify c) &&
    (List.finRange 22).all fun i => decide (0 < p i ∧ 0 < r.val i ∧ f.val i ≤ p i)

def check (D : Key → Node) (base top : List Entry) (l u : Rat) (G : Cap.Guide) (P Q : Book)
    (bs : List Cap.Arc) (t c p : Vec) (n : Nat) :=
  let d := stash D
  let U := Cap.board d.val base top l u
  let h := stash c
  allowed d.val U.read && finishTest U.read (stash p).val h.val
    (sweep (stash t).val U.read h.val n (build d.val G P Q bs))

end N18.Radial.TinyNative.Wing
