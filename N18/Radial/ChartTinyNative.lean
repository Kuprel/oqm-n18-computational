import N18.Radial.ChartFastShelf

namespace N18.Radial.TinyNative

abbrev Key := Fin 22
abbrev Vec := Key → Rat
abbrev Slot := Bool × Fin 3
abbrev Axis := Key × Slot
abbrev Cells := Axis → Axis → Rat

structure Box (α : Type) where
  val : α

def stash {n : Nat} {α : Type} (v : Fin n → α) : Box (Fin n → α) :=
  let a := Array.ofFn v
  ⟨fun i => a[i.val]'(by simp [a])⟩

def cache {α : Type} (f : Axis → α) : Box (Axis → α) :=
  let table (b : Bool) := stash (fun i => (stash fun j => f (i,b,j)).val)
  let s := table false
  let t := table true
  ⟨fun i => if i.2.1 then t.val i.1 i.2.2 else s.val i.1 i.2.2⟩

structure Coeff where
  same : Rat
  diff : Rat
  linear : Rat
  square : Rat

structure Patch where
  left : Key
  right : Key
  c : Coeff

namespace Coeff
def plus (x y : Coeff) : Coeff :=
  ⟨x.same+y.same,x.diff+y.diff,x.linear+y.linear,x.square+y.square⟩
def zero : Coeff := ⟨0,0,0,0⟩
def lookup (i j : Key) : List Patch → Coeff
  | [] => zero
  | q::ps =>
      (if i = q.left ∧ j = q.right then q.c else zero).plus (lookup i j ps)
def apply (c : Coeff) (i j : Slot) : Rat :=
  let x := i.2.val
  let y := j.2.val
  (if i.1 = j.1 then c.same else c.diff) +
    c.linear * ((x:Rat)+y-(x:Rat)*y) +
    c.square * ((if x+2 = y ∨ y+2 = x then 4 else 0) + (if x*y = 1 then 6 else 0))
end Coeff

def matrix (ps : List Patch) : Box Cells :=
  let f := stash (fun i : Key => (stash (fun j : Key =>
    (Coeff.lookup i j ps).plus (Coeff.lookup j i ps))).val)
  cache fun i => (cache fun j => (f.val i.1 j.1).apply i.2 j.2).val

def total (f : Vec) := ((List.finRange 22).map f).sum

def bySlot (f : Slot → Rat) :=
  (f (true,0) + (f (true,1) + f (true,2))) +
  (f (false,0) + (f (false,1) + f (false,2)))

def sum (f : Axis → Rat) := total fun i => bySlot (fun j => f (i,j))
def best (f : Slot → Rat) :=
  max (max (f (true,0)) (max (f (true,1)) (f (true,2))))
    (max (f (false,0)) (max (f (false,1)) (f (false,2))))

def dot (v p : Vec) := total (fun i => v i * p i)

structure Node where
  s : Bool
  b : Bool
  l : Rat
  m : Rat
  r : Rat
  deriving DecidableEq

def index (D : Key → Node) (k : Node) :=
  ((List.finRange 22).find? fun i => decide (D i = k)).getD 0

structure Entry where
  l : Node
  r : Node
  c : Coeff

def Entry.patch (D : Key → Node) (v : Entry) : Patch :=
  ⟨index D v.l,index D v.r,v.c⟩

def rise (a b z : Rat) :=
  if a = b then 1-a else (max (z-a) 0 - max (z-b) 0)/(b-a)

def basis (D : Key → Node) (s b : Bool) (z : Rat) : Box Vec :=
  stash fun i =>
    let k := D i
    if (s,b) = (k.s,k.b) then rise k.l k.m z - rise k.m k.r z else 0

structure Tile where
  s : Bool
  b : Bool
  l : Rat
  u : Rat
  v : Vec
  w : Vec
  low : Rat
  high : Rat

namespace Tile
variable (e : Tile)

def cap (i : Key) := max (e.v i) (e.w i)
def mass (i : Key) := e.cap i * (e.u-e.l)
def drop (p : Vec) :=
  let l := dot e.v p
  let u := dot e.w p
  decide (l ≤ e.low ∧ u ≤ e.high ∧ (l < e.low ∨ u < e.high))
end Tile

def cap (es : List Tile) : Box Vec :=
  stash fun i => (es.map (fun e => e.mass i)).sum

def weight (i : Slot) : Rat := if i.2 = 1 then 1/8 else 3/16
def rate (U : Cells) (p : Vec) (i : Axis) :=
  sum fun j => U i j * (weight j.2 * p j.1)

def prices (U : Cells) (p : Vec) : Box Vec :=
  stash fun k => best (fun s => rate U p (k,s))

def amount (t m : Vec) (a : Axis → Rat) (p : Rat) :=
  let q := max 0 p
  q * (27/2000) + sum fun j =>
    if m j.1 = 0 then 0 else max 0 (a j - q * t j.1) * (weight j.2 * m j.1)

def samples (t m : Vec) (a : Axis → Rat) :=
  (((List.finRange 22).filter fun k =>
    decide (0 < k.val ∧ k.val < 9 ∧ 0 < m k))).map
      (fun k => best (fun j => a (k,j) / t k))

def choose (t m : Vec) (a : Axis → Rat) (ps : List Rat) :=
  ps.foldr (fun p x => min (amount t m a p) x) (amount t m a 0)

def ceiling (t : Vec) (U : Cells) (m : Vec) : Box Vec :=
  stash fun k => best fun j =>
    let a := U (k,j)
    choose t m a (samples t m a)

def prune (es : List Tile) (p : Vec) := es.filter fun e => !e.drop p

def peel (t : Vec) (U : Cells) : Nat → List Tile → List Tile
  | 0,es => es
  | n+1,es => peel t U n (prune es (ceiling t U (cap es).val).val)

end N18.Radial.TinyNative
