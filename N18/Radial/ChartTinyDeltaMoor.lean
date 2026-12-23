import N18.Radial.ChartTinyDeltaSpray

namespace N18.Radial.TinyNative.Delta.Moor
open Port Quick Current Directed

structure Trio where
  z : Int
  lo : Int
  hi : Int

def Trio.add (a b : Trio) : Trio := ⟨a.z+b.z,a.lo+b.lo,a.hi+b.hi⟩
def Trio.times (a : Trio) (v : Int) : Trio := ⟨a.z*v,a.lo*v,a.hi*v⟩
def Trio.bill (a : Trio) (r : Line) :=
  a.z*r.offset + (if r.slope < 0 then a.lo else a.hi)*r.slope

structure Knot where
  full : Trio
  left : Trio
  right : Trio

def Knot.add (a b : Knot) : Knot :=
  ⟨a.full.add b.full,a.left.add b.left,a.right.add b.right⟩

def Knot.pay (d : Nat) (a : Knot) (f g : Line) (side : Bool) :=
  let p := if side then a.left else a.right
  2 * ((d:Int)*a.full.bill g + (p.bill f-p.bill g))

def Knot.zero : Knot := ⟨⟨0,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩

structure Piece where
  left : Int
  right : Int
  part : Slice

def Piece.lo (p : Piece) := min p.part.y.a p.part.y.b
def Piece.hi (p : Piece) := max p.part.y.a p.part.y.b

def Piece.knot (p : Piece) (j : Fin 3) :=
  let m := p.part.mass.get j
  let a : Trio := ⟨m,p.lo*m,p.hi*m⟩
  Knot.mk a (a.times p.left) (a.times p.right)

structure Tile where
  lo : Int
  hi : Int
  good : Bool
  knots : Row Knot

def start : Tile := ⟨radix,-radix,true,Vector.replicate 3 Knot.zero⟩

def push (d : Nat) (t : Tile) (p : Piece) : Tile :=
  ⟨min t.lo p.lo,max t.hi p.hi,
    t.good && decide (0 ≤ p.left ∧ p.left ≤ d ∧ 0 ≤ p.right ∧ p.right ≤ d),
    Vector.ofFn fun j => (t.knots.get j).add (p.knot j)⟩

def low (t : Tile) (r : Line) := r.offset + (if r.slope < 0 then t.hi else t.lo)*r.slope
def high (t : Tile) (r : Line) := r.offset + (if r.slope < 0 then t.lo else t.hi)*r.slope

@[inline] def priceAt (d : Nat) (e : Int) (ps : List Piece) (f g : Row Line) (j : Fin 3) (t : Tile) :=
  let a := f.get j
  let b := g.get j
  let z := t.knots.get j
  if t.good && decide (high t b ≤ low t a ∧ 0 ≤ low t b ∧ high t a ≤ e) then
    z.pay d a b true
  else if t.good && decide (high t a ≤ low t b ∧ 0 ≤ low t a ∧ high t b ≤ e) then
    z.pay d b a false
  else ps.foldl (fun v p => v + Port.pair d e p.part p.left f p.right g j) 0

inductive Batch
  | one (p : Slice)
  | many (i k : Key) (ps : List Piece) (t : Tile)

def insertPair (d : Nat) (i k : Key) (p : Piece) : List Batch → List Batch
  | .many j m ps t :: bs =>
    if i = j ∧ k = m then .many i k (p::ps) (push d t p) :: bs
    else .many i k [p] (push d start p) :: .many j m ps t :: bs
  | bs => .many i k [p] (push d start p) :: bs

def insert (d : Nat) (bs : List Batch) (p : Slice) :=
  match p.caps with
  | [(i,x),(k,y)] => insertPair d i k ⟨x,y,p⟩ bs
  | _ => .one p :: bs

@[noinline] def bunch (d : Nat) (ps : List Slice) := ps.foldl (insert d) []

def add (d : Nat) (e : Int) (m : Index Int) (w : Shelf Line) (v : Int) : Batch → Int
  | .one p => Port.add d e m w v p
  | .many i k ps t =>
    let f := w.get i
    let g := w.get k
    v + (priceAt d e ps f g 0 t + priceAt d e ps f g 1 t + priceAt d e ps f g 2 t)

@[noinline] def quote (d : Nat) (m : Index Int) (ps : List Batch) :=
  let w := Port.book m
  let z := ps.foldl (add d (100*Current.unit d) m w) 0
  (z : Rat) / (Current.finalUnit d : Rat)

def choose (d : Nat) (M : Current.Grid) (ps : List Batch) (b : Bool) : Values :=
  create fun i => if 1 ≤ i.1.val ∧ i.1.val ≤ 8 then
    quote d (M.get (i.1,b,i.2.2)) ps else 0

@[noinline] def prepare (U : Cells) (ps : List Vane.Pane) : Pair :=
  let d := Current.common (Current.numbers U ps)
  let M := Current.grid d U
  let xs := bunch d (ps.map (Current.slice d))
  ⟨choose d M xs true,choose d M xs false⟩

@[noinline] def front (x : Wind) (ts : List Sky.Tile) :=
  let g := x.desk.frame
  let F := Outline.family x.desk.nodes
  prepare x.raw (ts.flatMap (Fjord.loss (Fjord.stretch g) F g))

end N18.Radial.TinyNative.Delta.Moor
