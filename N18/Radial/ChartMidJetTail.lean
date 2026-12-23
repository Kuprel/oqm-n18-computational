import N18.Radial.ChartMidJetLanes
import N18.Radial.ChartMidJetIndex

namespace N18.Radial.Fast.ShortProduct.Horner

open DirectPath

def item (x y a : Word) :=
  let z := (0:UInt64).toInt64
  if Bolt.nearby y then
    let l := Lanes.floor (if z ≤ y.lo then x.lo else x.hi) y.lo
    let h := -Lanes.floor (if y.hi ≤ z then -x.lo else -x.hi) y.hi
    Fused.addPair a l h
  else a.sumB (x.prod y)

/-- A single accumulator stays in registers until an exceptional coefficient
    needs the general interval representation. -/
def roll (x : @& Word) (p : @& List Word) (lo hi : Int64) : Word :=
  match p with
  | [] => Word.mk lo hi none
  | a::as =>
    let y := Word.mk lo hi none
    let z := (0:UInt64).toInt64
    if Bolt.nearby y then
      let l := Lanes.floor (if z ≤ lo then x.lo else x.hi) lo
      let h := -Lanes.floor (if hi ≤ z then -x.lo else -x.hi) hi
      if Bolt.usable a && (Bolt.light l && Bolt.light h) then
        roll x as (a.lo+l) (a.hi+h)
      else as.foldl (item x) (Fused.addPair a l h)
    else as.foldl (item x) (a.sumB (x.prod y))

def eval (x : @& Word) (p : @& List Word) :=
  if Fused.fixed x then roll x p (0:UInt64).toInt64 (0:UInt64).toInt64
  else Bolt.eval x p.reverse

def cells (t : Tree) : Leaves :=
  cache fun i => (leaf 11 i.val t).map List.reverse

def atom (p : @& Leaves) (t : @& Tree) (r : @& Route) (k : @& Option Leaf) :=
  match k with
  | none => Borrow.run t r
  | some e =>
    match leafAt p e with
    | none => Borrow.run t r
    | some a => eval e.point a

def points (t : Table) : Signs Leaves := ⟨cells t.pos,cells t.neg⟩

def query (t : @& Table) (s : @& Signs Leaves) (r : @& Scan) (k : @& Option Leaf) :=
  match r with
  | .right p => atom s.pos t.pos p k
  | .left p =>
    let v := atom s.neg t.neg p k
    if t.odd then v.oppB else v
  | .both .. => Borrow.query t r

structure Map where
  first : Signs Leaves
  next : Signs Leaves

def pairMap (t : Library) : Map := ⟨points t.val.base,points t.val.dest⟩

structure Atlas where
  source : Triple Library
  store : Triple Edges.Shelf
  book : Triple Map

def prepare (t : Triple Library) (s : Triple Edges.Shelf) : Atlas :=
  ⟨t,s,⟨pairMap t.base,pairMap t.lat,pairMap t.axis⟩⟩

def load (f : Bool → Triple Library) (J : Edges.Store) :=
  save2 fun b => prepare (f b) (J.get b)

def pair (v : @& Duo) (a : @& Map) (l : @& Lookup) (k : @& Option Leaf) :=
  let x := query v.base a.first l.route k
  let y := query v.dest a.next l.route k
  (Lanes.interpolate l.left x y).hull (Lanes.interpolate l.right x y)

def value (a : @& Atlas) (l : @& Lookup) (k : @& Option Leaf) (z u : @& Word) :=
  let b := pair a.source.base.val a.book.base l k
  let p := pair a.source.lat.val a.book.lat l k
  let w := pair a.source.axis.val a.book.axis l k
  Lanes.acc (Lanes.acc b z p) u w

end N18.Radial.Fast.ShortProduct.Horner
