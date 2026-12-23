import N18.Radial.ChartTinyNativeBoard

namespace N18.Radial.TinyNative.Wing
open N18.Radial.Fast (Word)
open Cap (Slice Arc Guide turn envelope mix)

def allowance (u : Rat) : Rat :=
  if u ≤ 3/100 then 51/100000
  else if u ≤ 3/50 then 1/1000
  else if u ≤ 1/10 then 17/10000
  else if u ≤ 1/5 then 35/10000
  else if u ≤ 1/2 then 12/1000
  else if u ≤ 4/5 then 4/100
  else if u ≤ 19/20 then 17/100
  else 1/2

def scale (u : Rat) := (1+8*allowance u) * (100000000/99999999)

def overflow (l u a w : Rat) :=
  max 0 (w-max (l-a) (a-u)) + max 0 (w-(l+a))

def canopy (D : Key → Node) (s b : Bool) (l u w : Rat) (i : Key) :=
  let k := D i
  if (s,b)=(k.s,k.b) then
    max 0 (rise k.l k.m u - rise k.m k.r l +
      (overflow l u k.l w/(k.m-k.l)+overflow l u k.r w/(k.r-k.m))/2) else 0

structure Block where
  e : Tile
  peak : Vec

section
variable (J : Slice) (B : Arc)

def low := J.base B - 33/4000
def high := J.top B + 33/4000
def start := J.base B - 1/1000000
def finish := J.top B + 1/1000000
def deep := J.base B - 1/25000
def light := J.top B + 1/25000

def range :=
  let d := bitSign (turn B)
  if 9/1000 ≤ J.base B then envelope (d-1/20000) (d+1/20000)
  else envelope (-1-1/20000) (1+1/20000)

def amount (G : Guide) (P Q : Slopes) :=
  let s := mix P Q B.k (envelope (start J B) (finish J B))
    (envelope (low J B) (high J B)) (range J B)
    (encode (bitSign (turn B))) (envelope G.low G.high)
  max 0 ((s.a:Rat)/Word.unit)

def item (D : Key → Node) (G : Guide) (P Q : Slopes) : Block :=
  let α := scale (high J B)
  let v := stash fun i => α * canopy D B.k.straight B.b (deep J B) (light J B) (814/100000) i
  let a := amount J B G P Q * G.discount
  let h := stash (Cap.crest D B.k.straight B.b (low J B) (high J B))
  ⟨⟨B.k.straight,B.b,J.l,J.u,v.val,v.val,a*J.l,a*J.u⟩, h.val⟩
end

def build (D : Key → Node) (G : Guide) (P Q : Book) (bs : List Arc) :=
  bs.map fun B =>
    let p := P.pick B.k
    let q := Q.pick B.k
    B.cells.map fun J => item J B D G p q

def allowed (D : Key → Node) (U : Cells) :=
  Cap.allowed D U &&
    Cap.all fun i => Cap.all fun j =>
      decide (9 ≤ j.1.val → U i j ≤
        (if (D j.1).s then 80 else 1) * (if i.1.val < 9 then (D i.1).m else 0))

end N18.Radial.TinyNative.Wing
