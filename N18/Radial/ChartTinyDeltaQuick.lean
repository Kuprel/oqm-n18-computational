import N18.Radial.ChartTinyDeltaDesk

namespace N18.Radial.TinyNative.Delta


namespace Quick

abbrev Prices := Shelf Int
def radix : Int := Fast.Word.unit
def sq := radix*radix
def cube := sq*radix

def down (x : Rat) := (x*radix).floor
def up (x : Rat) := -down (-x)
def upDiv (x n : Int) := -((-x)/n)

def ask (p : Values) : Prices := create fun i => up (entry p i)

def pair (x y : Int) (v : Row Int) :=
  (radix-x)*(radix-y)*v.get 0 + (radix*(x+y)-2*x*y)*v.get 1 + x*y*v.get 2

def price (x y : Int) (v : Row Int) :=
  max (pair x x v) (max (pair x y v) (pair y y v))

def budget (vs : List (Int × Int)) :=
  let a := vs.foldl (fun x y => min x y.2) (100*cube)
  let b := vs.foldl (fun x y => max x y.2) 0
  min (radix*b) (radix*a+(vs.map fun z => z.1*(z.2-a)).sum)

structure Basis where
  x : Int
  y : Int
  caps : List (Key × Int)
  mass : Row Int

def readBasis (e : Envelope) : Basis :=
  ⟨down e.weights.low,down e.weights.high,
    e.caps.map (fun k => (k.1,up k.2)),Vector.ofFn fun j => up (e.mass.get j)⟩

def Basis.upper (e : Basis) (p : Prices) :=
  upDiv (budget (e.caps.map fun k => (k.2,price e.x e.y (p.get k.1)))) cube

def find : List (Key × Int) → Key → Int
  | [],_ => 0
  | (j,h)::xs,i => if i = j then h else find xs i

def Basis.measure (e : Basis) (i : Axis) :=
  (find e.caps i.1) * (e.mass.get i.2.2)

structure Clip where
  raw : Block
  k : Basis
  l : Int
  u : Int
  f : Int

def pack (b : Block) : Clip := ⟨b, readBasis b.e,down b.low,down b.high,radix⟩

def Clip.decode (b : Clip) : Block := {b.raw with frac := rat b.f}

def Clip.capacity (b : Clip) (i : Axis) :=
  let h := find b.k.caps i.1
  if h = 0 then 0 else h * b.k.mass.get i.2.2 * b.f

def Clip.ok (b : Clip) :=
  decide (0 ≤ b.raw.low ∧ b.raw.low ≤ b.raw.high ∧ b.raw.frac = 1 ∧
    rat b.k.x = b.raw.e.weights.low ∧ rat b.k.y = b.raw.e.weights.high) &&
  b.raw.e.caps.all (fun x => decide (0 ≤ x.2)) &&
  (List.finRange 3).all (fun i => decide (0 ≤ b.raw.e.mass.get i))

def cutAt (l u f a : Int) :=
  if a < l then 0 else if u ≤ a then f else min f (upDiv ((a-l)*radix) (u-l))

def Clip.cut (b : Clip) (p : Prices) := cutAt b.l b.u b.f (b.k.upper p)
def Clip.cull (b : Clip) (p : Prices) : Option Clip :=
  let f := b.cut p
  if 0 < f then some { b with f := f } else none

def prune (p : Prices) (bs : List Clip) := bs.filterMap fun b => b.cull p

@[noinline] def usage (bs : List Clip) : Values :=
  create fun i => (((bs.map fun b => b.capacity i).sum:Int):Rat) / cube

def improve (c : Values) (bs : List Clip) :=
  let y := usage bs
  create fun i => min (entry c i) (entry y i)

def peel (t : Vec) (U : Cells) : Nat → Values → List Clip → List Clip
  | 0,_,bs => bs
  | n+1,c,bs =>
    let m := improve c bs
    let p := ask (cost t U m)
    peel t U n m (prune p bs)

end Quick

end N18.Radial.TinyNative.Delta
