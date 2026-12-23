import N18.Radial.ChartTinyNativeSwift

namespace N18.Radial.TinyNative.Ridge
open N18.Radial.Fast (Word)
open Cap (Slice Arc turn envelope mix)
open Wing (canopy Block)

def allowance (r u : Rat) : Rat :=
  if u ≤ 3/100 then 64/1000*r
  else if u ≤ 3/50 then 128/1000*r
  else if u ≤ 1/10 then 22/100*r
  else if u ≤ 1/5 then 44/100*r
  else if u ≤ 1/2 then 14/10*r
  else if u ≤ 4/5 then 47/10*r
  else if u ≤ 19/20 then 21*r
  else 1/2

def scale (r u : Rat) := (1+8*allowance r u) * (1000000/999999)

structure Guide where
  low : Rat
  high : Rat
  discount : Rat
  floor : Rat
  r : Rat

section
variable (J : Slice) (B : Arc)

def low (r : Rat) := J.base B - 111/100*r
def high (r : Rat) := J.top B + 111/100*r
def start (r : Rat) := J.base B - 155/1000*r
def finish (r : Rat) := J.top B + 155/1000*r

def deep (r : Rat) := J.base B - 85/1000*r
def light (r : Rat) := J.top B + 85/1000*r

def axialRange (r : Rat) :=
  if 6/5*r ≤ J.base B then envelope (bitSign (turn B)-1/20000) (bitSign (turn B)+1/20000)
  else envelope (-1-1/20000) (1+1/20000)

def amount (G : Guide) (P Q : Slopes) :=
  let s := mix P Q B.k (envelope (start J B G.r) (finish J B G.r))
    (envelope (low J B G.r) (high J B G.r)) (axialRange J B G.r)
    (encode (bitSign (turn B))) (envelope G.low G.high)
  max 0 ((s.a:Rat)/Word.unit)

def charge (G : Guide) (a y : Rat) :=
  if (B.k.straight,B.b) = (true,true) then
    let v := max (3/4) a
    v*y + (v-100*G.r)*G.floor*(if 103/100*G.r ≤ J.l then y-103/100*G.r else 0)
  else a*(G.discount*y)

def item (D : Key → Node) (G : Guide) (P Q : Slopes) : Block :=
  let α := scale G.r (high J B G.r)
  let v := stash fun i => α * canopy D B.k.straight B.b (deep J B G.r)
    (light J B G.r) (1001/1000*G.r) i
  let a := amount J B G P Q
  let h := stash (Cap.crest D B.k.straight B.b (low J B G.r) (high J B G.r))
  ⟨⟨B.k.straight,B.b,J.l,J.u,v.val,v.val,charge J B G a J.l,charge J B G a J.u⟩, h.val⟩

end

def build (D : Key → Node) (G : Guide) (P Q : Book) (bs : List Arc) :=
  bs.map fun B =>
    let p := P.pick B.k
    let q := Q.pick B.k
    B.cells.map fun J => item J B D G p q

def exchange (w : Vec) (E : Block) : Block :=
  let v := max (1/1000000000000) (Wing.value E.peak w)
  ⟨{ E.e with low := down (E.e.low/v), high := down (E.e.high/v) }, E.peak⟩

def changeScale (w : Vec) (bs : List (List Block)) :=
  bs.map fun es => es.map (exchange w)

def finishTest (U : Cells) (p w c : Vec) (bs : List (List Block)) :=
  let b := changeScale w bs
  let r := Swift.amounts c p b
  let f := prices U r.val
  b.all (Wing.verify c) &&
    (List.finRange 22).all fun i => decide (0 < p i ∧ 0 < w i ∧ 0 < r.val i ∧ f.val i ≤ p i * w i)

def check (D : Key → Node) (base top : List Entry) (l u : Rat) (G : Guide) (P Q : Book)
    (bs : List Arc) (t c p w : Vec) (n : Nat) :=
  let d := stash D
  let U := Cap.board d.val base top l u
  let h := stash c
  Wing.allowed d.val U.read && finishTest U.read (stash p).val (stash w).val h.val
    (Swift.sweep (stash t).val U.read h.val n (build d.val G P Q bs))

end N18.Radial.TinyNative.Ridge
