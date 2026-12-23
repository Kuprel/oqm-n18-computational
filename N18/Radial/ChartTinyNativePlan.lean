import N18.Radial.ChartTinyNative

namespace N18.Radial.TinyNative

structure Pass where
  e : Tile
  a : Rat
  b : Rat

namespace Pass
variable (j : Pass)
def mass (i : Key) := j.e.mass i
def fee (i : Key) := (j.a+j.b)*j.mass i
def check (p : Vec) :=
  let q := max (dot j.e.v p) (dot j.e.w p)
  decide (0 ≤ j.a ∧ j.a ≤ j.b ∧ j.a*q ≤ j.e.low ∧ j.b*q ≤ j.e.high)
end Pass

def inspect (p : Vec) (i : Key) (r : Rat) : Rat → Rat → Rat → List Pass → Bool
  | _,m,b,[] => decide (m^2 ≤ r*b)
  | q,m,b,j::js =>
      j.check p && decide (q ≤ j.a ∧ m^2 ≤ r*b ∧
        m*(m+j.mass i) ≤ r*(b+j.a*j.mass i)) &&
        inspect p i r j.b (m+j.mass i) (b+j.fee i) js

def down (x : Rat) : Rat := ((x*1000000000000).floor:Rat)/1000000000000

def arrange (p : Vec) : List Tile → List Pass
  | [] => []
  | e::es =>
      let ps := arrange p es
      let upper := max (1/1000000000000:Rat) (max (dot e.v p) (dot e.w p))
      let b := min (down (e.high / upper)) ((ps.head?.map Pass.a).getD 100)
      let a := min b (down (e.low / upper))
      ⟨e,a,b⟩ :: ps

def plan (p : Vec) (es : List Tile) (i : Key) :=
  arrange p (es.filter fun e => decide (0 < e.cap i))

def verify (p r : Vec) (es : List Tile) :=
  (List.finRange 22).all (fun i => decide (0 < p i ∧ 0 < r i) &&
    inspect p i (r i) 0 0 0 (plan p es i))

def ask (i : Key) : Rat → Rat → List Pass → Rat
  | m,b,[] => max (1/1000000000000) (m^2/b)
  | m,b,j::js =>
      let x := m+j.mass i
      max (max (m^2/b) (m*x/(b+j.a*j.mass i))) (ask i x (b+j.fee i) js)

def weights (p : Vec) (es : List Tile) : Box Vec :=
  stash fun i => ask i 0 0 (plan p es i)

def valid (U : Cells) (p r : Vec) (es : List Tile) :=
  let w := prices U r
  verify p r es && (List.finRange 22).all (fun i => decide (w.val i ≤ p i))

def test (t : Vec) (U : Cells) (n : Nat) (p : Vec) (es : List Tile) :=
  let ts := peel t U n es
  valid U p (weights p ts).val ts

end N18.Radial.TinyNative
