import N18.Radial.ChartTinyNativeMemo

namespace N18.Radial.TinyNative.Cap
open N18.Radial.Fast

structure Guide where
  low : Rat
  high : Rat
  discount : Rat

structure Slice where
  l : Rat
  u : Rat

structure Arc where
  k : Kind
  b : Bool
  pos : Bool
  cells : List Slice

def turn (B : Arc) :=
  let v := if B.k = .half then !B.b else B.b
  if B.pos then v else !v

def allowance (u : Rat) : Rat :=
  if u ≤ 1/10 then 3/100000
  else if u ≤ 2/5 then 2/10000
  else if u ≤ 4/5 then 1/1000
  else if u ≤ 99/100 then 1/50
  else 1/2

def scale (u : Rat) := (1+8*allowance u) * (100000000/99999999)

def crest (D : Key → Node) (s b : Bool) (l u : Rat) (i : Key) :=
  let k := D i
  if (s,b) = (k.s,k.b) then max 0 (rise k.l k.m u - rise k.m k.r l) else 0

def envelope (l u : Rat) := (encode l).hull (encode u)

def slope (P : Slopes) (k : Kind) (X Z U E : Word) : Word :=
  if k.straight then
    let Y := (E.prod X).intersect Word.one.sym
    let s := scan Y
    ((P.base.query true s).sub (Z.prod (P.lat.query true s))).add (U.prod (P.axis.query true s))
  else
    let s := scan X
    let v := (P.base.query true s).add ((E.prod Z).prod (P.lat.query true s))
    if k = .half then v.opp else v

def corner (m : Int) (P Q : Word) :=
  let C := Word.pack m m
  let a := C.prod Word.one
  ((Word.one.sub a).prod P).add ((a.add (C.prod Word.zero)).prod Q)

def mix (P Q : Slopes) (k : Kind) (X Z U E M : Word) :=
  let a := slope P k X Z U E
  let b := slope Q k X Z U E
  (corner M.a b a).hull (corner M.b b a)

namespace Slice
variable (J : Slice) (B : Arc)

def base := B.k.root + if B.pos then J.l else -J.u
def top := B.k.root + if B.pos then J.u else -J.l
def low := J.base B - 3/25000
def high := J.top B + 3/25000
def start := J.base B - 1/50000
def finish := J.top B + 1/50000

def range :=
  let d := bitSign (turn B)
  if 1/5000 ≤ J.base B then envelope (d-1/100000000) (d+1/100000000)
  else envelope (-1-1/100000000) (1+1/100000000)

def amount (G : Guide) (P Q : Slopes) :=
  let s := mix P Q B.k (envelope (J.start B) (J.finish B))
    (envelope (J.low B) (J.high B)) (J.range B)
    (encode (bitSign (turn B))) (envelope G.low G.high)
  max 0 ((s.a:Rat)/Word.unit)

def item (D : Key → Node) (G : Guide) (P Q : Slopes) : Tile :=
  let w := scale (J.high B)
  let v := stash fun i => w * crest D B.k.straight B.b (J.low B) (J.high B) i
  let a := w * J.amount B G P Q * G.discount
  ⟨B.k.straight,B.b,J.l,J.u,v.val,v.val,a*J.l,a*J.u⟩
end Slice

def build (D : Key → Node) (G : Guide) (P Q : Book) (bs : List Arc) :=
  bs.map fun B =>
    let p := P.pick B.k
    let q := Q.pick B.k
    B.cells.map fun J => J.item B D G p q

end N18.Radial.TinyNative.Cap
